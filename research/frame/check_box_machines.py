"""Recompile the sealed box and the refilled box as machines: membership,
the lifetime ceilings and the paid rate as bounds on the total price of a
run, and the laws of every machine applied to each."""
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .check_alarm_machine import HERE, imports, report, stated
    from .check_machine import STANDARD
else:
    from check_alarm_machine import HERE, imports, report, stated
    from check_machine import STANDARD

SEALED = "SealedMachine"
REFILL = "RefillMachine"
REPORTS = {
    SEALED: {name: STANDARD for name in (
        "SealedMachine.member", "SealedMachine.toll", "SealedMachine.grows",
        "SealedMachine.shape", "SealedMachine.protocol_is_run", "SealedMachine.linear",
        "SealedMachine.ceiling", "SealedMachine.attained", "SealedMachine.law")},
    REFILL: {name: STANDARD for name in (
        "RefillMachine.member", "RefillMachine.toll", "RefillMachine.grows",
        "RefillMachine.noise_alone_cannot_be_read", "RefillMachine.price_counts",
        "RefillMachine.balance", "RefillMachine.shape", "RefillMachine.paid",
        "RefillMachine.deliveries_needed", "RefillMachine.law")},
}
# Each law must be stated on the machine, pass through the root theorem, and
# name the inequality about the noise that it takes from the model.
STATED = {
    SEALED: (
        "abbrev sealed (n : ℕ) (p : Prob) : System ℝ where",
        "  read := fun x => Sᵥₙ x",
        "  exact ⟨m, ((sealed n p).root m).1, fun x tr up => (sealed n p).floor m.1 tr x up,",
        "    fun x tr Λ good => linear p x tr Λ good⟩",
        "  have h := tick_gain (Site.all 1 n p) x\n  have c := mul_nonneg",
        "  obtain ⟨c, C, -, Cp, N, h⟩ := Lifetime.order p hp half dp target",
        "  have h := (Linked.sealed_memory (k := 1) (p := p)",
    ),
    REFILL: (
        "abbrev refilled (n : ℕ) (p : Prob) : System ℝ where",
        "  read := gone",
        "  exact ⟨m, ((refilled n p).root m).1, fun x tr up => (refilled n p).floor m.1 tr x up,",
        "  have h : left (act p m x) ≤ left x := local_loss (R := Safe) (does p m) x",
        "  exact Refill.paid p Φ (G ∘ₘ enc) Λ hp half dp some endtest",
    ),
}
NEEDS = {SEALED: ("Machine", "Lifetime", "Linked"), REFILL: ("SealedMachine", "Refill")}


def prepare(tmp):
    """Compile what both machines import, the sealed box included."""
    first = imports(tmp, SEALED)
    report(tmp, SEALED, REPORTS[SEALED])
    second = imports(tmp, REFILL, done=tuple(first) + (SEALED,))
    return first + [SEALED] + second


def check(tmp):
    for module in (SEALED, REFILL):
        stated(module, STATED[module])
    modules = prepare(tmp)
    for module, needed in NEEDS.items():
        for name in needed:
            if name not in modules:
                raise RuntimeError(f"{module} must import {name}")
    print(f"Compiled {len(modules)} modules.", flush=True)
    report(tmp, REFILL, REPORTS[REFILL])
    print("The sealed box and the refilled box are members of the machine; "
          "their ceilings and the paid rate bound the total price of their runs.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="box-machines-") as directory:
        check(directory)
    sys.exit(0)
