"""Pytest suite for ARR-2026-2MF2AYPVBX9V5T7Y (v2) exact zero-float verification."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf


def test_ast_zero_float_guard() -> None:
    res = vzf.ast_audit_zero_float(
        [
            ROOT / "src" / "verify_zero_float.py",
            ROOT / "tests" / "test_lsi_doob_assembly.py",
        ]
    )
    assert res == {"verify_zero_float.py": 0, "test_lsi_doob_assembly.py": 0}


def test_suite_1_lsi_mlsi_rothaus() -> None:
    res = vzf.verify_suite_1_lsi_mlsi_rothaus()
    assert res["linearization_coeff"] == 2
    assert res["ber_half_lsi"] == "1/2"


def test_suite_2_windowed_assembly_and_dobrushin() -> None:
    res = vzf.verify_suite_2_windowed_assembly_and_dobrushin()
    assert res["two_window_saturation_ratio"] == "1 - t"


def test_suite_3_doob_repair_and_remark28_refutation() -> None:
    res = vzf.verify_suite_3_doob_repair_and_remark28_refutation()
    assert res["K2_r_phys"] == "1/6"
    assert res["K2_mu1_row"] == "3/14"
    assert res["K3_r_phys"] == "7/10"
    assert res["K3_mu1_row"] == "7/11"


def test_suite_4_z2_gauge_slabs_and_rp() -> None:
    res = vzf.verify_suite_4_z2_gauge_slabs_and_rp()
    assert res["K16_gauge_commutes"] is True
    assert res["z2_1plaq_poly_u4_all_positive"] is True
    assert res["z2_2plaq_spd_x2"] is True


def test_suite_5_obstructions_and_v1_audit() -> None:
    res = vzf.verify_suite_5_obstructions_and_v1_audit()
    assert res["d4_plaquettes_unoriented"] == 6
    assert res["geom_factor_bracket"] == "(84/100, 85/100)"
