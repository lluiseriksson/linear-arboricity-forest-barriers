# Constructive Acyclic Path-Rank Bounds, Zero-Slack Saturation, and Matched-Degree-4 Peeling Barriers for the Linear Arboricity Conjecture

Formal Lean 4.36.0 (`Init`-only, `0 sorry`, `0 Classical.choice`, `0 Mathlib`), AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ (`16/16` SHA-256 certificates `C01–C16`), and `62/62` `pytest` monograph investigating the **Linear Arboricity Conjecture** ($\mathrm{la}(G) \le \lceil(\Delta(G)+1)/2\rceil$, active LTS targets `LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R1.H2.R1.H1` and `.variants.regular`).

## Verified Results
- **Lean 4.36.0 Kernel (`-DwarningAsError=true`)**: **31/31 audited theorems** across `lean/LinearArboricity.lean` (15 universal) and `lean/LinearArboricityCerts.lean` (16 `decide` witnesses) verified by `lean/AuditAxioms.lean` with **0 `Classical.choice`**, **0 `sorryAx`**, and **0 Mathlib imports**:
  - Directed-acyclic path-rank ceiling via constructive `argMaxRank` (`linear_forest_edges_le_n_minus_one`: $|F| \le n - 1$).
  - Unified constructive Akiyama–Exoo–Harary lower bound (`lac_simple_regular_lower_bound`): $\lceil(d+1)/2\rceil \le k$ for every simple $d$-regular graph ($d \ge 1, n \ge d + 1$), splitting even (`lac_even_regular_lower_bound`) and odd (`lac_odd_regular_lower_bound`).
  - Complete-graph edge budgets (`complete_even_lac_budget`, `complete_odd_lac_budget`) achieving $\mathrm{la}(K_{2t}) = t$ (zero slack) and $\mathrm{la}(K_{2t+1}) = t + 1$ (exact slack $t$).
  - Endpoint forcing (`linear_forest_min_endpoints_universal`, $2|V| \le \sum d + \mathrm{countOnes}$) refuting strict degree-4 independence on $K_6$ (`k6_peeling_forces_two_deg4`) and clarifying why `R1.H2.R1.H2.R1.H1` uses the matched-degree-4 condition $\Delta(S_4) \le 1$ (`r1_h2_local_peeling_ok`), plus 16 kernel `decide` certifications across $K_4$, Petersen, Tietze $J_3$, Blanuša $S_1$, Flower $J_5$, $K_5$, $K_{4,4}$, $Q_4$, $K_6$, $K_{5,5}$, Clebsch ($V=16$), $K_7$, $K_8$ and `R1.H2` matching peels.
- **Exact-$\mathbb{Z}/\mathbb{Q}$ (`scripts/verify_linear_arboricity.py`)**: `16/16` canonical SHA-256 certificates (`C01–C16`) + `MANIFEST.json`, verified **AST-clean** (`float_literals: 0`, `ast_div: 0`, `float_calls: 0`) and **62/62 `pytest`** checks (`tests/test_adversarial.py`).
- **Figures & Paper**: `3` 300-DPI PNGs (`figures/`) + clean `pdflatex` monograph (`paper/main.pdf`, `0` warnings / overfull).

## Verification
```bash
lake build LinearArboricity LinearArboricityCerts
lake env lean lean/AuditAxioms.lean
python scripts/verify_linear_arboricity.py
pytest -v
```
