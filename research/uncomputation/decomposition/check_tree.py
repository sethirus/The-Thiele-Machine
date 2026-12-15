"""Rebuild the tree bounds and check the proof objects in an empty directory."""
from pathlib import Path
import resource
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from stem.diagram import LONG_TABLE, generate, emit_layer
from higher.free_strip import generate_strip


HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "monograph/checks/ch22_toll.v"


def main():
    # The 14,594 nested let bindings need more than the 8 MiB Linux default.
    # Change only this process and its children, preserving the hard limit.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 64 * 1024 * 1024
    if soft != resource.RLIM_INFINITY and soft < stack:
        if hard != resource.RLIM_INFINITY and hard < stack:
            raise RuntimeError("Tree replay needs a stack limit of at least 64 MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
    with TemporaryDirectory(prefix="tree-proof-") as directory:
        root = Path(directory)
        generate(root / "Upper.v")
        generate(root / "Two.v", LONG_TABLE, long=True)
        generate_strip(root / "SixStrip.v", emit_layer)
        files = [
            (HERE.parents[2] / "coq/kernel/nfi/UniversalCertificationCost.v", 1),
            (BASE, 152), (HERE / "TreeHome.v", 6), (HERE / "TreePrices.v", 2),
            (HERE / "stem/StemBoard.v", 0), (root / "Upper.v", 0),
            (HERE / "stem/Checks.v", 0), (HERE / "stem/Projection.v", 0),
            (HERE / "stem/StemProof.v", 2),
            (HERE / "stem/Cut.v", 1), (HERE / "stem/Track.v", 1),
            (HERE / "stem/Bridge.v", 2), (HERE / "stem/Layout.v", 0),
            (HERE / "stem/FirstJump.v", 4),
            (HERE / "stem/Residue.v", 1), (HERE / "stem/Retained.v", 3),
            (HERE / "stem/Mixed.v", 0), (HERE / "stem/Anchor.v", 0),
            (HERE / "stem/Release.v", 1), (HERE / "stem/Signals.v", 0),
            (HERE / "stem/Five.v", 1), (HERE / "stem/Second.v", 2),
            (HERE / "stem/LongLayout.v", 1), (HERE / "stem/LongBoard.v", 0),
            (HERE / "stem/Shared.v", 0), (root / "Two.v", 0),
            (HERE / "stem/Double.v", 0), (HERE / "stem/StepProof.v", 0),
            (HERE / "stem/Jump.v", 4),
            (HERE / "stem/Footprint.v", 0), (HERE / "stem/StripLock.v", 1),
            (HERE / "stem/Unfold.v", 1),
            (HERE / "stem/TreeLaw.v", 4),
            (HERE / "stem/CleanFloor.v", 1), (HERE / "stem/LastPeak.v", 1),
            (HERE / "stem/Stranded.v", 2), (HERE / "stem/BackCut.v", 1),
            (HERE / "stem/ForwardCut.v", 0), (HERE / "stem/PriceCut.v", 0),
            (HERE / "stem/TripCut.v", 1), (HERE / "stem/ReturnEnd.v", 1),
            (HERE / "stem/TwoHome.v", 1), (HERE / "stem/ReturnGap.v", 2),
            (HERE / "higher/TallLimit.v", 1),
            (HERE / "higher/TallCut.v", 1), (HERE / "higher/Restart.v", 1),
            (HERE / "higher/Thrift.v", 0), (HERE / "higher/NoWaste.v", 1),
            (HERE / "higher/TallGuard.v", 0), (HERE / "higher/TallTrip.v", 1),
            (HERE / "higher/High.v", 1), (root / "SixStrip.v", 0),
            (HERE / "higher/SixLaw.v", 0), (HERE / "higher/SixForward.v", 0),
            (HERE / "higher/Carry.v", 0), (HERE / "higher/Rule.v", 0),
            (HERE / "higher/ThirdCheck.v", 0), (HERE / "higher/BridgeSix.v", 0),
            (HERE / "higher/Ending.v", 0), (HERE / "higher/LastPayment.v", 1),
            (HERE / "higher/TallReturn.v", 1),
        ]
        for source, count in files:
            if source.parent != root:
                copyfile(source, root / source.name)
            print("Compiling", source.name, flush=True)
            proof = run(["coqc", "-q", source.name], cwd=root, text=True,
                        stdout=PIPE, check=True)
            if proof.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"{source.name} unexpected assumptions report\n{proof.stdout}")
        print("Rechecking all modules", flush=True)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *(f.stem for f, _ in files)], cwd=root, check=True)
        print("Root prices and minimum-room returns verified through height 133.")


if __name__ == "__main__":
    main()
