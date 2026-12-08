import ast
import hashlib
import json
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")
SCRIPT = ROOT.joinpath("scripts", "verify_linear_arboricity.py")
MANIFEST_PATH = ROOT.joinpath("MANIFEST.json")


def load_cert(name: str) -> dict:
    return json.loads(CERT_DIR.joinpath(f"{name}.json").read_text(encoding="utf-8"))


def test_ast_purity_zero_float_zero_div():
    src = SCRIPT.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and type(node.value).__name__ == "float"), node
        assert not isinstance(node, ast.Div), node
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_manifest_exists_and_16_certs():
    m = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert len(m["files"]) == 16
    assert m["ast_purity"] == {"float_literals": 0, "ast_div": 0, "float_calls": 0}


@pytest.mark.parametrize("idx", range(16))
def test_manifest_sha256_integrity(idx: int):
    m = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    fname = sorted(m["files"].keys())[idx]
    fpath = CERT_DIR.joinpath(fname)
    assert fpath.exists()
    raw = fpath.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == m["files"][fname]["sha256"]
    assert len(raw) == m["files"][fname]["bytes"]


def test_c01_cubic_and_snarks():
    d = load_cert("C01_cubic_snarks_la2")
    assert d["count"] == 8 and d["all_la_eq_2"] is True


@pytest.mark.parametrize("idx", range(8))
def test_c01_each_cubic_la2(idx: int):
    d = load_cert("C01_cubic_snarks_la2")
    it = d["items"][idx]
    assert it["k"] == 2 and it["satisfies_lac"] is True and sum(it["forest_sizes"]) == it["E"]


@pytest.mark.parametrize("idx", range(5))
def test_c02_quartic_la3(idx: int):
    d = load_cert("C02_quartic_d4_regular_la3")
    it = d["items"][idx]
    assert it["k"] == 3 and it["Delta"] == 4 and it["satisfies_lac"] is True


@pytest.mark.parametrize("idx", range(3))
def test_c03_quintic_la3(idx: int):
    d = load_cert("C03_quintic_d5_regular_la3")
    it = d["items"][idx]
    assert it["k"] == 3 and it["Delta"] == 5 and it["satisfies_lac"] is True


@pytest.mark.parametrize("idx", range(8))
def test_c04_complete_k3_to_k10(idx: int):
    d = load_cert("C04_complete_graphs_k3_to_k10")
    r = d["rows"][idx]
    assert r["k"] == (r["V"] + 1) // 2 and r["satisfies_lac"] is True


@pytest.mark.parametrize("idx", range(8))
def test_c05_bipartite_k_dd(idx: int):
    d = load_cert("C05_complete_bipartite_k_dd")
    r = d["rows"][idx]
    assert r["k"] == (r["Delta"] + 2) // 2 and r["satisfies_lac"] is True


def test_c06_hypercubes():
    d = load_cert("C06_hypercube_family")
    assert len(d["q1_to_q4"]) == 4
    for r in d["q1_to_q4"]:
        assert r["satisfies_lac"] is True
    assert d["q5_lower_bound"] == 3


def test_c07_k6_strict_indep_refutation():
    d = load_cert("C07_k6_deg4_anti_adjacency_obstruction")
    assert d["strict_independent_deg4_exists"] is False
    assert d["k6_linear_forests_exhaustive"] > 0


def test_c08_r1_h2_peeling_witnesses():
    d = load_cert("C08_r1_h2_matching_peel_witnesses")
    assert len(d["items"]) == 3
    for it in d["items"]:
        assert it["max_rem_deg"] <= 4
        assert it["deg4_induced_max_deg"] <= 1


def test_c09_hamiltonian_peeling_law():
    d = load_cert("C09_hamiltonian_path_peeling_law")
    assert d["all_deg4_eq_2"] is True
    for r in d["rows"]:
        assert r["peel_len"] == r["V"] - 1 and r["deg4_count"] == 2


def test_c10_la_vs_euler_scc():
    d = load_cert("C10_la_vs_euler_cycle_cover_contrast")
    for r in d["rows"]:
        assert r["la"] == 2 and r["la_excess"] == 0
        if not r["3col"]:
            assert r["scc_min_layers"] == 4


def test_c11_regular_lower_bounds():
    d = load_cert("C11_universal_regular_lower_bound_sweep")
    assert d["all_forced"] is True and d["checked_regular_pairs"] > 150


def test_c12_star_parity():
    d = load_cert("C12_star_parity_separation")
    for r in d["rows"]:
        assert r["la_star"] == (r["Delta"] + 1) // 2
        if r["Delta"] % 2 == 0:
            assert r["strict_gap"] == 1
        else:
            assert r["strict_gap"] == 0


def test_c13_bipartite_slack():
    d = load_cert("C13_bipartite_slack_census")
    for r in d["rows"]:
        assert r["slack"] >= 0 and r["capacity"] >= r["E"]


def test_c14_zero_slack_k_2t():
    d = load_cert("C14_even_complete_zero_slack_saturation")
    for r in d["rows"]:
        assert r["slack"] == 0
        assert all(sz == r["V"] - 1 for sz in r["forest_sizes"])


def test_c15_odd_complete_slack_t():
    d = load_cert("C15_odd_complete_exact_slack_t")
    for r in d["rows"]:
        assert r["slack"] == r["t"]


def test_c16_arboricity_vs_la():
    d = load_cert("C16_arboricity_vs_linear_arboricity_gap")
    rows = {r["graph"]: r for r in d["rows"]}
    assert rows["Star_K1_5"]["la"] == 3 and rows["Star_K1_5"]["arboricity"] == 1
    assert rows["Star_K1_9"]["la"] == 5 and rows["Star_K1_9"]["arboricity"] == 1
