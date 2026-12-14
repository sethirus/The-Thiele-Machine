"""The original memory ledger entry names particular Coq conclusions."""
import pytest

from research.frame.check_memory import claims, reports


def test_named_results_include_both_sides_of_half():
    listed = claims()
    assert sum(map(len, listed.values())) == 27
    assert {"share_identity", "share_symmetric"} <= set(listed["ch21_dephasing_share.v"])
    assert set(listed["quantum/entropy_from_matrices.v"]) == {
        "single_site_entropy", "tensor_entropy", "matrix_tick_budget",
        "decoded_one_bit", "decoded_k_bits", "nearby_comparison",
    }


def test_no_report_is_not_a_closed_proof():
    clean = "Closed under the global context\n"
    real = "Axioms:\nClassicalDedekindReals.sig_forall_dec\n  : forall P : nat -> Prop,\n"
    reports(clean + real, 2)
    with pytest.raises(ValueError, match="Expected 2"):
        reports(clean, 2)
    with pytest.raises(ValueError, match="Unrecognized"):
        reports(clean + real + "User.claim : False\n", 2)
    with pytest.raises(ValueError, match="Unrecognized"):
        reports(clean + "Axioms:\n", 2)
