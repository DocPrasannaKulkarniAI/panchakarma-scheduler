"""
🌿 Panchakarma Therapy Scheduler  v2
─────────────────────────────────────────────────────────────────
Features:
  • Up to 9 back-to-back treatments per patient (same room, same therapist set)
  • Free-text course duration (1 day, 7 days, 14 days, etc.)
  • Multi-day schedule freeze: Day 1 template repeated for all N days
  • Auto-reassign if a therapist is absent on any day
  • Day-by-day navigation with tabs
  • Per-day "Mark Absent" and "Modify Assignment" tools
  • Dashboard: Room View | Therapist View | Timeline Grid
  • Excel download with one sheet per day + workload + conflicts

Working hours  :  6:00 AM – 6:00 PM
Breaks         :  9:00–9:30 AM | 12:30–1:30 PM
Pairing rule   :  If ANY treatment in the session requires a pair,
                  the whole session gets 1 Junior + 1 Senior (same gender)
Gender rule    :  Therapist gender must match patient gender
"""

import copy, io, uuid
from datetime import datetime, timedelta

import pandas as pd
import streamlit as st

# ══════════════════════════════════════════════════════════════════
# CONSTANTS
# ══════════════════════════════════════════════════════════════════

DAY_START  = 0    # minutes from 6:00 AM
DAY_END    = 720  # 6:00 PM
BREAKS     = [(180, 210), (390, 450)]   # 9:00-9:30, 12:30-1:30
WORK_MINS  = DAY_END - sum(e - s for s, e in BREAKS)   # 630
BASE_DT    = datetime(2000, 1, 1, 6, 0)
MAX_TX_PER_PATIENT = 9

TREATMENTS = {
    # ── 2-therapist (Junior + Senior pair) ──────────────────────
    "Abhyanga":                     {"duration": 60, "requires_pair": True},
    "Udwarthana":                   {"duration": 45, "requires_pair": True},
    "Pizhichil":                    {"duration": 60, "requires_pair": True},
    "Shashtika Shaali Pinda Sweda": {"duration": 60, "requires_pair": True},
    # ── Single therapist ────────────────────────────────────────
    "Shirodhara":                   {"duration": 60, "requires_pair": False},
    "Takradhara":                   {"duration": 45, "requires_pair": False},
    "Nadi Sweda":                   {"duration": 30, "requires_pair": False},
    "Nasya":                        {"duration": 30, "requires_pair": False},
    "Kati Basti":                   {"duration": 30, "requires_pair": False},
    "Janu Basti":                   {"duration": 30, "requires_pair": False},
    "Greeva Basti":                 {"duration": 30, "requires_pair": False},
    "Basti":                        {"duration": 45, "requires_pair": False},
    "Vamana":                       {"duration": 60, "requires_pair": False},
    "Virechana":                    {"duration": 60, "requires_pair": False},
    "Raktamokshana":                {"duration": 30, "requires_pair": False},
    "Agnikarma":                    {"duration": 30, "requires_pair": False},
    "Kriyakalpa":                   {"duration": 30, "requires_pair": False},
    "Dhoomapana":                   {"duration": 20, "requires_pair": False},
    "Netra Tarpana":                {"duration": 30, "requires_pair": False},
    "Shirovasti":                   {"duration": 45, "requires_pair": False},
}
TX_NAMES = sorted(TREATMENTS.keys())


# ══════════════════════════════════════════════════════════════════
# UTILITY FUNCTIONS
# ══════════════════════════════════════════════════════════════════

def m2s(m: int) -> str:
    """Convert minutes-from-6AM to 12-hour time string."""
    return (BASE_DT + timedelta(minutes=m)).strftime("%I:%M %p")

def overlaps(s1, e1, s2, e2) -> bool:
    return s1 < e2 and e1 > s2

def compute_timeline(start_min: int, treatments: list):
    """
    Build a per-treatment timeline starting at start_min.
    Each treatment is pushed past any break it would cross.
    Returns [(tname, t_start, t_end), ...] or None if the last
    treatment goes past end of day.
    """
    timeline = []
    cur = start_min
    for tname in treatments:
        dur = TREATMENTS[tname]["duration"]
        # If we're currently inside a break, advance to its end
        for b0, b1 in BREAKS:
            if b0 <= cur < b1:
                cur = b1
        # If this treatment would cross a break, push past it
        for b0, b1 in BREAKS:
            if cur < b0 and cur + dur > b0:
                cur = b1
        t_start, t_end = cur, cur + dur
        if t_end > DAY_END:
            return None
        timeline.append((tname, t_start, t_end))
        cur = t_end
    return timeline

def safe_int(val, default=1) -> int:
    try:
        return max(1, int(str(val).strip()))
    except Exception:
        return default


# ══════════════════════════════════════════════════════════════════
# SCHEDULER ENGINE  (single day)
# ══════════════════════════════════════════════════════════════════

class DayScheduler:
    """
    Greedy scheduler for one day.
    • Walk-in slots reserved first.
    • Patients scheduled in listed order.
    • Same room + same therapist set for the full session.
    """

    def __init__(self, num_rooms: int, therapists: list,
                 unavail_names: list, walkin_count: int):
        self.num_rooms     = num_rooms
        self.therapists    = copy.deepcopy(therapists)
        self.unavail_set   = set(unavail_names)
        self.walkin_count  = walkin_count
        self.room_busy     = [[] for _ in range(num_rooms)]
        self.assignments   = []
        self.conflicts     = []

    # ── Availability helpers ───────────────────────────────────

    def _r_free(self, r, s, e):
        return not any(overlaps(s, e, a, b) for a, b in self.room_busy[r])

    def _t_free(self, idx, s, e):
        return not any(overlaps(s, e, a, b) for a, b in self.therapists[idx]["busy"])

    def _avail_idxs(self, gender=None):
        return [
            i for i, t in enumerate(self.therapists)
            if t["name"] not in self.unavail_set
            and (gender is None or t["gender"] == gender)
        ]

    def _find_room(self, s, e):
        for r in range(self.num_rooms):
            if self._r_free(r, s, e):
                return r
        return None

    def _find_therapists(self, gender, needs_pair, s, e):
        """Return [idx, ...] or None."""
        cands = [i for i in self._avail_idxs(gender) if self._t_free(i, s, e)]
        jrs   = [i for i in cands if self.therapists[i]["level"] == "Junior"]
        srs   = [i for i in cands if self.therapists[i]["level"] == "Senior"]
        if needs_pair:
            return [jrs[0], srs[0]] if (jrs and srs) else None
        return [jrs[0]] if jrs else ([srs[0]] if srs else None)

    # ── Core booking ───────────────────────────────────────────

    def _book(self, patient: dict, timeline: list, room: int,
              t_idxs: list, slot_type: str = "Scheduled"):
        s = timeline[0][1]
        e = timeline[-1][2]
        self.room_busy[room].append((s, e))
        for i in t_idxs:
            self.therapists[i]["busy"].append((s, e))

        t_label = " + ".join(
            f"{self.therapists[i]['name']} ({self.therapists[i]['level']})"
            for i in t_idxs
        )
        self.assignments.append({
            "type":          slot_type,
            "patient_id":    patient.get("id", ""),
            "patient_name":  patient["name"],
            "gender":        patient["gender"],
            "treatments":    patient["treatments"],
            "treatment_str": " → ".join(patient["treatments"]),
            "course_days":   patient.get("course_days", 1),
            "room":          room,
            "start_min":     s,
            "end_min":       e,
            "t_idxs":        list(t_idxs),
            "therapist_str": t_label,
            "timeline":      timeline,
            # Display-friendly
            "Room":          f"Room {room + 1}",
            "Start":         m2s(s),
            "End":           m2s(e),
            "Therapists":    t_label,
        })

    def _schedule_patient(self, patient: dict) -> bool:
        txs        = patient["treatments"]
        needs_pair = any(TREATMENTS.get(t, {}).get("requires_pair", False) for t in txs)
        gender     = patient["gender"]

        for start in range(DAY_START, DAY_END, 5):
            tl = compute_timeline(start, txs)
            if tl is None:
                continue
            s, e = tl[0][1], tl[-1][2]
            room = self._find_room(s, e)
            if room is None:
                continue
            t_idxs = self._find_therapists(gender, needs_pair, s, e)
            if t_idxs is None:
                continue
            self._book(patient, tl, room, t_idxs)
            return True

        # Failure diagnostics
        reasons = []
        g_ts = [t for t in self.therapists
                if t["gender"] == gender and t["name"] not in self.unavail_set]
        if not g_ts:
            reasons.append(f"no {gender.lower()} therapists in roster")
        elif needs_pair:
            if not any(t["level"] == "Junior" for t in g_ts):
                reasons.append(f"no {gender.lower()} Junior therapist available")
            if not any(t["level"] == "Senior" for t in g_ts):
                reasons.append(f"no {gender.lower()} Senior therapist available")
        if not reasons:
            reasons.append("all rooms / therapists fully booked for this session")

        self.conflicts.append({
            "Patient":    patient["name"],
            "Treatments": " → ".join(txs),
            "Gender":     gender,
            "Reason":     "; ".join(reasons),
        })
        return False

    def _reserve_walkins(self):
        reserved = 0
        for start in range(DAY_START, DAY_END, 90):
            if reserved >= self.walkin_count:
                break
            s, e = start, start + 60
            if e > DAY_END:
                continue
            if any(overlaps(s, e, b0, b1) for b0, b1 in BREAKS):
                continue
            room = self._find_room(s, e)
            if room is None:
                continue
            self.room_busy[room].append((s, e))
            self.assignments.append({
                "type":          "Walk-in",
                "patient_id":    f"walkin_{reserved + 1}",
                "patient_name":  f"Walk-in #{reserved + 1}",
                "gender":        "—",
                "treatments":    [],
                "treatment_str": "(Reserved for Walk-in)",
                "course_days":   1,
                "room":          room,
                "start_min":     s,
                "end_min":       e,
                "t_idxs":        [],
                "therapist_str": "Assign on arrival",
                "timeline":      [(f"Walk-in #{reserved + 1}", s, e)],
                "Room":          f"Room {room + 1}",
                "Start":         m2s(s),
                "End":           m2s(e),
                "Therapists":    "Assign on arrival",
            })
            reserved += 1

    # ── Public run ─────────────────────────────────────────────

    def run(self, patients: list) -> "DayScheduler":
        self._reserve_walkins()
        for p in patients:
            self._schedule_patient(p)
        return self

    # ── Output helpers ─────────────────────────────────────────

    def get_schedule_df(self) -> pd.DataFrame:
        COLS = ["Type", "Patient", "Gender", "Treatments",
                "Room", "Start", "End", "Therapists"]
        if not self.assignments:
            return pd.DataFrame(columns=COLS)
        rows = [{
            "Type":       a["type"],
            "Patient":    a["patient_name"],
            "Gender":     a["gender"],
            "Treatments": a["treatment_str"],
            "Room":       a["Room"],
            "Start":      a["Start"],
            "End":        a["End"],
            "Therapists": a["therapist_str"],
        } for a in self.assignments]
        return pd.DataFrame(rows)

    def get_conflicts_df(self) -> pd.DataFrame:
        COLS = ["Patient", "Treatments", "Gender", "Reason"]
        return (pd.DataFrame(self.conflicts)
                if self.conflicts
                else pd.DataFrame(columns=COLS))

    def get_workload_df(self) -> pd.DataFrame:
        rows = []
        for t in self.therapists:
            if t["name"] in self.unavail_set:
                continue
            bm = sum(e - s for s, e in t["busy"])
            rows.append({
                "Therapist":     t["name"],
                "Gender":        t["gender"],
                "Level":         t["level"],
                "Sessions":      len(t["busy"]),
                "Busy (min)":    bm,
                "Utilization %": round(bm / WORK_MINS * 100, 1),
            })
        return pd.DataFrame(rows) if rows else pd.DataFrame()

    def get_room_grid(self) -> pd.DataFrame:
        slots = list(range(DAY_START, DAY_END, 30))
        grid  = {f"Room {r + 1}": [""] * len(slots)
                 for r in range(self.num_rooms)}

        for a in self.assignments:
            rl = f"Room {a['room'] + 1}"
            for tname, ts, te in a["timeline"]:
                for idx, ss in enumerate(slots):
                    if overlaps(ss, ss + 30, ts, te):
                        cell = (f"⚐ Walk-in" if a["type"] == "Walk-in"
                                else f"{a['patient_name']} | {tname}")
                        existing = grid[rl][idx]
                        grid[rl][idx] = (existing + "\n" + cell) if existing else cell

        labels = [
            m2s(m) + (" ☕" if any(overlaps(m, m + 30, b0, b1) for b0, b1 in BREAKS) else "")
            for m in slots
        ]
        df = pd.DataFrame(grid, index=labels)
        df.index.name = "Time Slot"
        return df


# ══════════════════════════════════════════════════════════════════
# MULTI-DAY FREEZE ENGINE
# ══════════════════════════════════════════════════════════════════

def _make_workload(assignments, therapists, unavail_names):
    t_busy = {t["name"]: [] for t in therapists}
    for a in assignments:
        if a["type"] == "Walk-in":
            continue
        for idx in a.get("t_idxs", []):
            if idx < len(therapists):
                t_busy[therapists[idx]["name"]].append((a["start_min"], a["end_min"]))
    rows = []
    for t in therapists:
        if t["name"] in set(unavail_names):
            continue
        bm = sum(e - s for s, e in t_busy[t["name"]])
        rows.append({
            "Therapist":     t["name"],
            "Gender":        t["gender"],
            "Level":         t["level"],
            "Sessions":      len(t_busy[t["name"]]),
            "Busy (min)":    bm,
            "Utilization %": round(bm / WORK_MINS * 100, 1),
        })
    return pd.DataFrame(rows) if rows else pd.DataFrame()


def schedule_frozen_day(day1_assignments: list, therapists: list,
                        num_rooms: int, unavail_names: list) -> tuple:
    """
    Reproduce a day using Day-1 template.
    Unavailable therapists are replaced with the next available
    same-gender + same-level therapist.
    Returns (assignments, conflicts).
    """
    unavail_set = set(unavail_names)
    t_busy  = {t["name"]: [] for t in therapists}
    room_busy = [[] for _ in range(num_rooms)]
    assignments = []
    conflicts   = []

    def t_free(name, s, e):
        return not any(overlaps(s, e, a, b) for a, b in t_busy.get(name, []))

    def find_replacement(gender, level, s, e):
        for t in therapists:
            if (t["gender"] == gender and t["level"] == level
                    and t["name"] not in unavail_set
                    and t_free(t["name"], s, e)):
                return t
        return None

    for a in day1_assignments:
        s, e, room = a["start_min"], a["end_min"], a["room"]

        if room >= num_rooms:
            conflicts.append({
                "Patient":    a["patient_name"],
                "Treatments": a["treatment_str"],
                "Gender":     a["gender"],
                "Reason":     f"Original Room {room + 1} no longer configured",
            })
            continue

        room_busy[room].append((s, e))

        if a["type"] == "Walk-in":
            assignments.append(copy.deepcopy(a))
            continue

        new_parts, new_idxs, failed = [], [], False

        for orig_idx in a.get("t_idxs", []):
            if orig_idx >= len(therapists):
                new_parts.append("⚠️ Invalid reference")
                failed = True
                continue
            orig_t = therapists[orig_idx]

            if orig_t["name"] not in unavail_set and t_free(orig_t["name"], s, e):
                new_idxs.append(orig_idx)
                new_parts.append(f"{orig_t['name']} ({orig_t['level']})")
                t_busy[orig_t["name"]].append((s, e))
            else:
                rep = find_replacement(orig_t["gender"], orig_t["level"], s, e)
                if rep:
                    rep_idx = next(i for i, t in enumerate(therapists)
                                   if t["name"] == rep["name"])
                    new_idxs.append(rep_idx)
                    new_parts.append(f"{rep['name']} ({rep['level']}) ↺")
                    t_busy[rep["name"]].append((s, e))
                else:
                    new_parts.append(f"⚠️ No {orig_t['level']} {orig_t['gender']} available")
                    failed = True

        new_a = copy.deepcopy(a)
        new_a.update({
            "t_idxs":        new_idxs,
            "therapist_str": " + ".join(new_parts),
            "Therapists":    " + ".join(new_parts),
        })
        assignments.append(new_a)
        if failed:
            conflicts.append({
                "Patient":    a["patient_name"],
                "Treatments": a["treatment_str"],
                "Gender":     a["gender"],
                "Reason":     "Could not replace an unavailable therapist",
            })

    return assignments, conflicts


def build_multi_day_schedule(patients, therapists, num_rooms,
                              walkin_count, unavailability):
    """
    Build complete schedule for all days.
    unavailability: {day_num: [therapist_name, ...]}
    Returns (schedule_dict, max_days).
    """
    max_days = max((safe_int(p.get("course_days", 1)) for p in patients), default=1)
    result   = {}

    # Day 1 – fresh schedule
    sch1 = DayScheduler(num_rooms, therapists,
                        unavailability.get(1, []), walkin_count)
    sch1.run(patients)
    result[1] = {
        "assignments": sch1.assignments,
        "conflicts":   sch1.conflicts,
        "workload":    sch1.get_workload_df(),
    }

    # Days 2..N – freeze
    for day in range(2, max_days + 1):
        active_ids = {
            p["id"] for p in patients
            if safe_int(p.get("course_days", 1)) >= day
        }
        day1_active = [
            a for a in result[1]["assignments"]
            if a["patient_id"] in active_ids or a["type"] == "Walk-in"
        ]
        asn, cfl = schedule_frozen_day(
            day1_active, therapists, num_rooms,
            unavailability.get(day, [])
        )
        result[day] = {
            "assignments": asn,
            "conflicts":   cfl,
            "workload":    _make_workload(asn, therapists,
                                          unavailability.get(day, [])),
        }

    return result, max_days


def regenerate_single_day(day: int, state: dict):
    """Re-run schedule_frozen_day for one day using current unavailability."""
    patients    = state["patients"]
    therapists  = state["therapists"]
    num_rooms   = state["num_rooms"]
    walkin_count = state["walkin_count"]
    unavail     = state["unavailability"]
    schedule    = state["multi_day_schedule"]

    if day == 1:
        sch = DayScheduler(num_rooms, therapists, unavail.get(1, []), walkin_count)
        sch.run(patients)
        schedule[1] = {
            "assignments": sch.assignments,
            "conflicts":   sch.conflicts,
            "workload":    sch.get_workload_df(),
        }
    else:
        active_ids = {
            p["id"] for p in patients
            if safe_int(p.get("course_days", 1)) >= day
        }
        day1_active = [
            a for a in schedule[1]["assignments"]
            if a["patient_id"] in active_ids or a["type"] == "Walk-in"
        ]
        asn, cfl = schedule_frozen_day(
            day1_active, therapists, num_rooms, unavail.get(day, [])
        )
        schedule[day] = {
            "assignments": asn,
            "conflicts":   cfl,
            "workload":    _make_workload(asn, therapists, unavail.get(day, [])),
        }


# ══════════════════════════════════════════════════════════════════
# STREAMLIT UI
# ══════════════════════════════════════════════════════════════════

st.set_page_config(
    page_title="Panchakarma Scheduler",
    page_icon="🌿",
    layout="wide",
)

st.markdown("""
<style>
  .stTabs [data-baseweb="tab"]        { font-size:14px; padding:6px 14px; }
  .card {
    padding:10px 14px; border-radius:8px; margin:5px 0;
    border-left:4px solid #66bb6a; background:#f1f8f1; font-size:13px;
  }
  .card-walkin  { border-left-color:#ffa726; background:#fff8e1; }
  .card-conflict{ border-left-color:#ef5350; background:#fff0f0; }
  .card-warning { color:#d32f2f; font-weight:bold; }
  .day-tab-header { font-size:15px; font-weight:600; margin-bottom:4px; }
</style>
""", unsafe_allow_html=True)

st.title("🌿 Panchakarma Therapy Scheduler")
st.divider()

# ── Session State ────────────────────────────────────────────────
for key, default in [
    ("therapists",          []),
    ("patients",            []),
    ("multi_day_schedule",  None),
    ("max_days",            1),
    ("unavailability",      {}),   # {day: [name, ...]}
    ("num_rooms_val",       4),
    ("walkin_count_val",    2),
]:
    if key not in st.session_state:
        st.session_state[key] = default


# ══════════════════════════════════════════════════════════════════
# SIDEBAR
# ══════════════════════════════════════════════════════════════════

with st.sidebar:
    st.header("⚙️ Resource Setup")

    num_rooms    = st.number_input("🏥 Treatment Rooms",          min_value=1, max_value=50, value=4, step=1)
    walkin_count = st.number_input("🚶 Walk-in Slots to Reserve", min_value=0, max_value=20, value=2, step=1)

    st.divider()
    st.subheader("➕ Add Therapist")

    with st.form("therapist_form", clear_on_submit=True):
        t_name   = st.text_input("Name")
        cg, cl   = st.columns(2)
        t_gender = cg.selectbox("Gender", ["Male", "Female"])
        t_level  = cl.selectbox("Level",  ["Junior", "Senior"])
        if st.form_submit_button("Add ➕", use_container_width=True):
            if t_name.strip():
                st.session_state.therapists.append({
                    "name":   t_name.strip(),
                    "gender": t_gender,
                    "level":  t_level,
                    "busy":   [],
                })
                st.session_state.multi_day_schedule = None  # invalidate
                st.rerun()
            else:
                st.warning("Enter a name.")

    if st.session_state.therapists:
        st.divider()
        st.subheader("👥 Roster")
        for i, t in enumerate(st.session_state.therapists):
            badge  = "🔵" if t["level"] == "Senior" else "⚪"
            g_icon = "♂" if t["gender"] == "Male" else "♀"
            c1, c2 = st.columns([5, 1])
            c1.markdown(f"{badge} **{t['name']}** {g_icon} · {t['level']}")
            if c2.button("✕", key=f"del_t_{i}"):
                st.session_state.therapists.pop(i)
                st.session_state.multi_day_schedule = None
                st.rerun()

        mj = sum(1 for t in st.session_state.therapists if t["gender"]=="Male"   and t["level"]=="Junior")
        ms = sum(1 for t in st.session_state.therapists if t["gender"]=="Male"   and t["level"]=="Senior")
        fj = sum(1 for t in st.session_state.therapists if t["gender"]=="Female" and t["level"]=="Junior")
        fs = sum(1 for t in st.session_state.therapists if t["gender"]=="Female" and t["level"]=="Senior")
        st.caption(f"♂ {mj} Jr · {ms} Sr  |  ♀ {fj} Jr · {fs} Sr")

        if st.button("🗑️ Clear All Therapists", use_container_width=True):
            st.session_state.therapists = []
            st.session_state.multi_day_schedule = None
            st.rerun()


# ══════════════════════════════════════════════════════════════════
# MAIN TABS
# ══════════════════════════════════════════════════════════════════

TAB_PATIENTS, TAB_SCHEDULE, TAB_DASHBOARD, TAB_DOWNLOAD = st.tabs([
    "📋 Patients",
    "📅 Schedule",
    "📊 Dashboard",
    "📥 Download",
])


# ────────────────────────────────────────────────────────────────
# TAB 1 — PATIENTS
# ────────────────────────────────────────────────────────────────

with TAB_PATIENTS:
    st.subheader("Add Today's Patient")

    with st.form("patient_form", clear_on_submit=True):
        c1, c2, c3 = st.columns([2, 1, 1])
        p_name   = c1.text_input("Patient Name")
        p_gender = c2.selectbox("Gender", ["Male", "Female"])
        p_course = c3.text_input("Course Duration (days)", value="7",
                                  help="Enter any number, e.g. 1, 3, 5, 7, 14")

        st.markdown("**Treatments (in order, top → bottom):**")
        selected_txs = []
        cols = st.columns(3)
        for idx in range(MAX_TX_PER_PATIENT):
            col = cols[idx % 3]
            choice = col.selectbox(
                f"Treatment {idx + 1}",
                ["(none)"] + TX_NAMES,
                key=f"tx_{idx}",
            )
            if choice != "(none)":
                selected_txs.append(choice)

        # Show total duration hint
        if selected_txs:
            total_dur = sum(TREATMENTS[t]["duration"] for t in selected_txs)
            needs_p   = any(TREATMENTS[t]["requires_pair"] for t in selected_txs)
            st.caption(
                f"✅ {len(selected_txs)} treatment(s) selected  •  "
                f"⏱ ~{total_dur} min total session  •  "
                f"👥 {'1 Junior + 1 Senior required' if needs_p else '1 therapist required'}"
            )

        if st.form_submit_button("➕ Add Patient", use_container_width=True, type="primary"):
            if not p_name.strip():
                st.warning("Enter a patient name.")
            elif not selected_txs:
                st.warning("Select at least one treatment.")
            else:
                st.session_state.patients.append({
                    "id":          str(uuid.uuid4()),
                    "name":        p_name.strip(),
                    "gender":      p_gender,
                    "treatments":  selected_txs,
                    "course_days": safe_int(p_course, 1),
                })
                st.session_state.multi_day_schedule = None
                st.rerun()

    # ── Patient list ────────────────────────────────────────────
    if st.session_state.patients:
        st.divider()
        st.subheader(f"Today's Patient List  ({len(st.session_state.patients)} patients)")

        rows = []
        for p in st.session_state.patients:
            total_dur = sum(TREATMENTS[t]["duration"] for t in p["treatments"])
            needs_p   = any(TREATMENTS[t]["requires_pair"] for t in p["treatments"])
            rows.append({
                "Name":           p["name"],
                "Gender":         p["gender"],
                "Treatments":     " → ".join(p["treatments"]),
                "Total (min)":    total_dur,
                "Pair Required":  "✓" if needs_p else "✗",
                "Course Days":    p["course_days"],
            })
        st.dataframe(pd.DataFrame(rows), use_container_width=True)

        ca, cb, _ = st.columns([1, 1, 4])
        if ca.button("🗑️ Clear All Patients", use_container_width=True):
            st.session_state.patients = []
            st.session_state.multi_day_schedule = None
            st.rerun()
        if cb.button("↩ Remove Last", use_container_width=True):
            st.session_state.patients.pop()
            st.session_state.multi_day_schedule = None
            st.rerun()
    else:
        st.info("No patients added yet. Use the form above.")


# ────────────────────────────────────────────────────────────────
# TAB 2 — SCHEDULE  (with day sub-tabs)
# ────────────────────────────────────────────────────────────────

with TAB_SCHEDULE:
    if not st.session_state.therapists:
        st.warning("⚠️ Add therapists in the sidebar first.")
    elif not st.session_state.patients:
        st.warning("⚠️ Add patients in the Patients tab first.")
    else:
        gc, gi = st.columns([1, 3])
        with gi:
            st.markdown(
                f"**{len(st.session_state.patients)}** patients · "
                f"**{len(st.session_state.therapists)}** therapists · "
                f"**{int(num_rooms)}** rooms · "
                f"**{int(walkin_count)}** walk-in slot(s)"
            )
        with gc:
            if st.button("🗓️ Generate Full Schedule", type="primary", use_container_width=True):
                sched, max_d = build_multi_day_schedule(
                    patients      = st.session_state.patients,
                    therapists    = st.session_state.therapists,
                    num_rooms     = int(num_rooms),
                    walkin_count  = int(walkin_count),
                    unavailability = st.session_state.unavailability,
                )
                st.session_state.multi_day_schedule = sched
                st.session_state.max_days           = max_d
                st.session_state.num_rooms_val      = int(num_rooms)
                st.session_state.walkin_count_val   = int(walkin_count)

    # ── Day tabs ─────────────────────────────────────────────────
    if st.session_state.multi_day_schedule:
        max_d     = st.session_state.max_days
        day_tabs  = st.tabs([f"Day {d}" for d in range(1, max_d + 1)])

        for d, dt in enumerate(day_tabs, start=1):
            with dt:
                day_data = st.session_state.multi_day_schedule.get(d)
                if day_data is None:
                    st.info("No schedule for this day.")
                    continue

                asns     = day_data["assignments"]
                confs    = day_data["conflicts"]
                wkld     = day_data["workload"]

                # ── Conflict alerts ───────────────────────────
                if confs:
                    st.error(f"⚠️ {len(confs)} unscheduled patient(s) on Day {d}")
                    for c in confs:
                        st.markdown(
                            f'<div class="card card-conflict">❌ <b>{c["Patient"]}</b> '
                            f'({c["Treatments"]}) — {c["Reason"]}</div>',
                            unsafe_allow_html=True,
                        )
                else:
                    active_count = sum(1 for a in asns if a["type"] == "Scheduled")
                    st.success(f"✅ Day {d}: {active_count} patient(s) scheduled, no conflicts")

                # ── Schedule table ────────────────────────────
                if asns:
                    df_d = pd.DataFrame([{
                        "Type":       a["type"],
                        "Patient":    a["patient_name"],
                        "Gender":     a["gender"],
                        "Treatments": a["treatment_str"],
                        "Room":       a["Room"],
                        "Start":      a["Start"],
                        "End":        a["End"],
                        "Therapists": a["therapist_str"],
                    } for a in asns])

                    def _hi(row):
                        if row["Type"] == "Walk-in":
                            return ["background:#fff8e1; color:#7b5800"] * len(row)
                        if "⚠️" in str(row.get("Therapists", "")):
                            return ["background:#fff0f0"] * len(row)
                        return [""] * len(row)

                    st.dataframe(
                        df_d.style.apply(_hi, axis=1),
                        use_container_width=True, height=380,
                    )

                # ── Mark Therapists Absent ────────────────────
                with st.expander(f"⚕️ Mark Therapists Absent — Day {d}"):
                    t_names = [t["name"] for t in st.session_state.therapists]
                    current_unavail = st.session_state.unavailability.get(d, [])
                    new_unavail = st.multiselect(
                        "Select therapists absent today:",
                        t_names,
                        default=current_unavail,
                        key=f"unavail_{d}",
                    )
                    if st.button(f"Update & Regenerate Day {d}", key=f"regen_{d}"):
                        st.session_state.unavailability[d] = new_unavail
                        regenerate_single_day(d, {
                            "patients":           st.session_state.patients,
                            "therapists":         st.session_state.therapists,
                            "num_rooms":          st.session_state.num_rooms_val,
                            "walkin_count":       st.session_state.walkin_count_val,
                            "unavailability":     st.session_state.unavailability,
                            "multi_day_schedule": st.session_state.multi_day_schedule,
                        })
                        st.success(f"Day {d} regenerated with updated availability.")
                        st.rerun()

                # ── Modify Assignment ─────────────────────────
                with st.expander(f"✏️ Modify Assignment — Day {d}"):
                    sched_asns = [a for a in asns if a["type"] == "Scheduled"]
                    if not sched_asns:
                        st.info("No scheduled assignments to modify.")
                    else:
                        p_choices = [a["patient_name"] for a in sched_asns]
                        sel = st.selectbox("Select Patient", p_choices, key=f"mod_sel_{d}")
                        a_match = next((a for a in sched_asns if a["patient_name"] == sel), None)

                        if a_match:
                            mc1, mc2 = st.columns(2)
                            new_room_num = mc1.number_input(
                                "New Room #",
                                min_value=1,
                                max_value=int(st.session_state.num_rooms_val),
                                value=a_match["room"] + 1,
                                key=f"mod_room_{d}_{sel}",
                            )
                            t_name_list = [t["name"] for t in st.session_state.therapists]
                            cur_t_names = [
                                st.session_state.therapists[i]["name"]
                                for i in a_match.get("t_idxs", [])
                                if i < len(st.session_state.therapists)
                            ]
                            new_t_names = mc2.multiselect(
                                "Therapists (max 2)",
                                t_name_list,
                                default=cur_t_names,
                                key=f"mod_t_{d}_{sel}",
                                max_selections=2,
                            )
                            if st.button("Apply Change", key=f"mod_apply_{d}_{sel}"):
                                # Find index in original list
                                a_idx = next(
                                    i for i, a in enumerate(
                                        st.session_state.multi_day_schedule[d]["assignments"]
                                    )
                                    if a["patient_name"] == sel and a["type"] == "Scheduled"
                                )
                                new_idxs = [
                                    i for i, t in enumerate(st.session_state.therapists)
                                    if t["name"] in new_t_names
                                ]
                                new_label = " + ".join(
                                    f"{st.session_state.therapists[i]['name']} "
                                    f"({st.session_state.therapists[i]['level']})"
                                    for i in new_idxs
                                )
                                entry = st.session_state.multi_day_schedule[d]["assignments"][a_idx]
                                entry["room"]          = int(new_room_num) - 1
                                entry["Room"]          = f"Room {int(new_room_num)}"
                                entry["t_idxs"]        = new_idxs
                                entry["therapist_str"] = new_label
                                entry["Therapists"]    = new_label
                                st.success(f"Updated {sel} on Day {d}.")
                                st.rerun()

                # ── Room Grid ────────────────────────────────
                with st.expander(f"🗓️ Room × Time Grid — Day {d}"):
                    tmp_sch = DayScheduler(
                        st.session_state.num_rooms_val,
                        st.session_state.therapists, [], 0
                    )
                    tmp_sch.assignments = asns
                    tmp_sch.room_busy   = [[] for _ in range(st.session_state.num_rooms_val)]
                    grid_df = tmp_sch.get_room_grid()

                    def _sg(df):
                        out = pd.DataFrame("", index=df.index, columns=df.columns)
                        for lbl in df.index:
                            if "☕" in lbl:
                                out.loc[lbl] = "background:#f5f5f5;color:#bbb;font-style:italic"
                        return out

                    st.dataframe(
                        grid_df.style.apply(_sg, axis=None),
                        use_container_width=True, height=500,
                    )


# ────────────────────────────────────────────────────────────────
# TAB 3 — DASHBOARD
# ────────────────────────────────────────────────────────────────

with TAB_DASHBOARD:
    if not st.session_state.multi_day_schedule:
        st.info("Generate a schedule first to see the dashboard.")
    else:
        dc1, dc2 = st.columns([1, 2])
        dash_day = dc1.selectbox(
            "Select Day",
            list(range(1, st.session_state.max_days + 1)),
            format_func=lambda d: f"Day {d}",
            key="dash_day_sel",
        )
        view = dc2.radio(
            "View",
            ["🏥 Room View", "👤 Therapist View", "⏰ Timeline Grid"],
            horizontal=True,
            key="dash_view",
        )

        day_data = st.session_state.multi_day_schedule.get(dash_day, {})
        asns     = day_data.get("assignments", [])
        wkld     = day_data.get("workload", pd.DataFrame())

        st.divider()

        # ── Room View ─────────────────────────────────────────
        if view == "🏥 Room View":
            rooms_used = sorted(set(a["room"] for a in asns))
            if not rooms_used:
                st.info("No assignments for this day.")
            else:
                n_cols = min(len(rooms_used), 4)
                cols   = st.columns(n_cols)
                for ci, r in enumerate(rooms_used):
                    room_asns = sorted(
                        [a for a in asns if a["room"] == r],
                        key=lambda a: a["start_min"],
                    )
                    with cols[ci % n_cols]:
                        st.markdown(f"#### 🏥 Room {r + 1}")
                        for a in room_asns:
                            cls = "card-walkin" if a["type"] == "Walk-in" else "card"
                            warn = " card-warning" if "⚠️" in a["therapist_str"] else ""
                            st.markdown(
                                f'<div class="card {cls}{warn}">'
                                f'<b>{a["patient_name"]}</b><br>'
                                f'{a["treatment_str"]}<br>'
                                f'🕐 {a["Start"]} – {a["End"]}<br>'
                                f'<small>👤 {a["therapist_str"]}</small>'
                                f'</div>',
                                unsafe_allow_html=True,
                            )

        # ── Therapist View ────────────────────────────────────
        elif view == "👤 Therapist View":
            st.markdown("**Each therapist's sessions for the selected day:**")
            for t in st.session_state.therapists:
                t_asns = [
                    a for a in asns
                    if a["type"] != "Walk-in"
                    and any(
                        st.session_state.therapists[i]["name"] == t["name"]
                        for i in a.get("t_idxs", [])
                        if i < len(st.session_state.therapists)
                    )
                ]
                badge = "🔵" if t["level"] == "Senior" else "⚪"
                g_icon = "♂" if t["gender"] == "Male" else "♀"
                header = f"{badge} **{t['name']}** {g_icon} · {t['level']}  — {len(t_asns)} session(s)"
                unavail_on_day = t["name"] in set(
                    st.session_state.unavailability.get(dash_day, [])
                )
                if unavail_on_day:
                    st.markdown(f"~~{header}~~ 🔴 *Absent*")
                    continue
                with st.expander(header, expanded=bool(t_asns)):
                    if not t_asns:
                        st.caption("No sessions assigned.")
                    for a in sorted(t_asns, key=lambda x: x["start_min"]):
                        st.markdown(
                            f'<div class="card">'
                            f'<b>{a["patient_name"]}</b> | {a["treatment_str"]}<br>'
                            f'🕐 {a["Start"]} – {a["End"]} | {a["Room"]}'
                            f'</div>',
                            unsafe_allow_html=True,
                        )

            # Workload table
            if not wkld.empty:
                st.divider()
                st.subheader("📊 Workload Summary")
                c1, c2, c3, c4 = st.columns(4)
                c1.metric("Therapists", len(wkld))
                c2.metric("Total Sessions", int(wkld["Sessions"].sum()))
                c3.metric("Avg Utilization", f"{wkld['Utilization %'].mean():.1f}%")
                over = int((wkld["Utilization %"] > 80).sum())
                c4.metric("Overloaded (>80%)", over,
                          delta="⚠️" if over else None, delta_color="inverse")

                def _cu(val):
                    if isinstance(val, (int, float)):
                        if val > 80: return "color:red;font-weight:bold"
                        if val > 60: return "color:orange"
                        return "color:green"
                    return ""

                st.dataframe(
                    wkld.style.map(_cu, subset=["Utilization %"]),
                    use_container_width=True,
                )

        # ── Timeline Grid ─────────────────────────────────────
        elif view == "⏰ Timeline Grid":
            tmp_sch = DayScheduler(
                st.session_state.num_rooms_val,
                st.session_state.therapists, [], 0
            )
            tmp_sch.assignments = asns
            tmp_sch.room_busy   = [[] for _ in range(st.session_state.num_rooms_val)]
            grid_df = tmp_sch.get_room_grid()

            def _sg2(df):
                out = pd.DataFrame("", index=df.index, columns=df.columns)
                for lbl in df.index:
                    if "☕" in lbl:
                        out.loc[lbl] = "background:#f5f5f5;color:#bbb;font-style:italic"
                return out

            st.caption("Rows = 30-min time slots · Columns = rooms · ☕ = break · ⚐ = walk-in")
            st.dataframe(
                grid_df.style.apply(_sg2, axis=None),
                use_container_width=True, height=600,
            )


# ────────────────────────────────────────────────────────────────
# TAB 4 — DOWNLOAD
# ────────────────────────────────────────────────────────────────

with TAB_DOWNLOAD:
    if not st.session_state.multi_day_schedule:
        st.info("Generate a schedule first to enable download.")
    else:
        st.subheader("📥 Download Full Schedule (Excel)")
        st.markdown(
            "The file contains one sheet per day, plus a **Workload** sheet "
            "and a **Conflicts** sheet."
        )

        buffer = io.BytesIO()
        with pd.ExcelWriter(buffer, engine="openpyxl") as writer:
            all_conflicts = []
            for d in range(1, st.session_state.max_days + 1):
                day_data = st.session_state.multi_day_schedule.get(d, {})
                asns     = day_data.get("assignments", [])
                wkld     = day_data.get("workload", pd.DataFrame())
                cfl      = day_data.get("conflicts", [])

                if asns:
                    df_day = pd.DataFrame([{
                        "Type":       a["type"],
                        "Patient":    a["patient_name"],
                        "Gender":     a["gender"],
                        "Treatments": a["treatment_str"],
                        "Room":       a["Room"],
                        "Start":      a["Start"],
                        "End":        a["End"],
                        "Therapists": a["therapist_str"],
                    } for a in asns])
                    df_day.to_excel(writer, sheet_name=f"Day {d}", index=False)

                if not wkld.empty:
                    wkld_copy = wkld.copy()
                    wkld_copy.insert(0, "Day", d)
                    # append to combined workload handled below

                for c in cfl:
                    all_conflicts.append({"Day": d, **c})

            # Combined workload across all days
            wkld_frames = []
            for d in range(1, st.session_state.max_days + 1):
                wkld_d = st.session_state.multi_day_schedule.get(d, {}).get("workload", pd.DataFrame())
                if not wkld_d.empty:
                    wkld_copy = wkld_d.copy()
                    wkld_copy.insert(0, "Day", d)
                    wkld_frames.append(wkld_copy)

            if wkld_frames:
                pd.concat(wkld_frames, ignore_index=True).to_excel(
                    writer, sheet_name="Workload", index=False
                )
            if all_conflicts:
                pd.DataFrame(all_conflicts).to_excel(
                    writer, sheet_name="Conflicts", index=False
                )

        today_str = datetime.now().strftime("%Y-%m-%d")
        st.download_button(
            label     = "📥 Download Schedule.xlsx",
            data      = buffer.getvalue(),
            file_name = f"panchakarma_schedule_{today_str}.xlsx",
            mime      = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
            type      = "primary",
        )
        st.caption(
            f"Sheets: Day 1 … Day {st.session_state.max_days}  ·  "
            "Workload (all days combined)  ·  Conflicts"
        )
