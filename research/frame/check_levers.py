"""Check the exact trails, finite minima and all-horizon levers of rows 93 and 98."""
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
FILES = {
    "ch21_levers": "levers_need_T_plus_3 commuting_levers_need_2T_plus_2",
    "ch21_levers_general": (
        "idle_places_a idle_places_b idle_lever_moves_a idle_lever_moves_b "
        "small_box_holds_starts levers_reach_T_plus_3 commuting_levers_reach_2T_plus_2 "
        "commuting_levers_need_2T_plus_2_general commuting_forever_reach_2T_plus_3"),
    "ch21_levers_boxes": (
        "T_plus_3_box T_plus_3_box_does_not_commute two_T_plus_2_box "
        "forever_T_plus_3_box forever_commuting_2T_plus_3_box"),
    "ch21_levers_forever": "commuting_forever_levers_need_2T_plus_3",
    "TwoArms": (
        "commute F_projects G_projects F_closed G_closed carrier_exact carrier_nodup "
        "carrier_size retains_through_horizon infinite_commute infinite_F_injective "
        "infinite_G_injective infinite_F_projects infinite_G_projects"),
}


def require_closed(names, output):
    if output.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError(f"Unexpected lever assumptions for {names}")


def main():
    with TemporaryDirectory(prefix="lever-trails-") as tmp:
        args = ["-Q", ".", "Minimal"]
        for name in ("CompleteHost", *FILES):
            folder = "minimal" if name in ("CompleteHost", "TwoArms") else "monograph/checks"
            src = name + ".v"
            copyfile(ROOT / folder / src, Path(tmp) / src)
            subprocess.run(["coqc", "-q", "-noglob", *args, src], cwd=tmp, check=True,
                           stdout=subprocess.DEVNULL)
        names = [f"{module}.{theorem}" for module, theorems in FILES.items()
                 for theorem in theorems.split()]
        # Qualify the results. Several files use their own definition of reach.
        src = "From Minimal Require " + " ".join(FILES) + ".\n"
        src += "".join(f"Print Assumptions {key}.\n" for key in names)
        (Path(tmp) / "Reports.v").write_text(src)
        result = subprocess.run(["coqc", "-q", "-noglob", *args, "Reports.v"], cwd=tmp,
                                stdout=subprocess.PIPE, text=True, check=True)
        require_closed(names, result.stdout)
        print(f"Checked {len(names)} lever results, including both named lists.", flush=True)
        subprocess.run(["coqchk", "-silent", *args, *("Minimal." + name for name in FILES)],
                       cwd=tmp, check=True)


if __name__ == "__main__":
    main()
