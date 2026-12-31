# Stage 15 R1 Pre-Registration: Out-of-Sample Test of `H5d` (`43P_PREREGISTRATION.md`)

> **Generated (UTC)**: `2026-12-07T06:25:25Z`  
> **Protocol**: Pre-registered BEFORE any R1 SAT/SMT solving (`SPEC.md §2.3`). Zero SAT/SMT solvers invoked during target generation, simulation, or `H5d` classification.  
> **Target Count**: `40` fresh modular restriction targets across `TOdd` (`14`), `CEven` (`14`), `S_sys` (`12`), at moduli `16` (`12`), `32` (`14`), `64` (`14`).

---

## 1. Exact Frozen `H5d` Definition (`SPEC.md §2.2`)

For any target `R` at modulus `M_r in {16, 32, 64}` with allowed residue set `V <= Z / M_r Z`:
1. **Residue Graph `G_R`**:
   - **`TOdd`**: `V <= Z / M_r Z`; transitions `r -> (r // 2 + u*(M_r//2)) mod M_r` (even `r`) and `r -> T(r + u*M_r) mod M_r` (`u in {0,1}`, odd `r`), restricted to `V x V`.
   - **`CEven`**: Exact `C`-transitions on `V`: odd `r -> (3r+1) mod M_r` (included iff `(3r+1) mod M_r in V`), even `r -> {r//2, r//2 + M_r//2} mod M_r` (`V x V`). **Explicit convention (`SPEC.md §2.2`)**: `lambda(G_R)` for `CEven` is computed on the induced `T`-transition graph `G_T` obtained after removing odd residues whose `(3r+1) mod M_r not in V` (matching `42S_OBSTRUCTION_SPECTRA.md:63-70`; `lambda(G_T) > 1 iff lambda(G_C) > 1`, verified on all 14 `CEven` targets).
   - **`S_sys`**: `V <= Z_odd / M_r Z`; transitions `r -> SyrStep(r + u*M_r) mod M_r` for `u in {0, 1, 2, 3}` covering mod-8/16/32/64 `/4` and `/2` carries (`V x V`).
2. **Tarjan SCC & `lambda(G_R)`**: Nontrivial SCC `C` has `lambda(C) > 1` iff `C` is NOT a simple directed cycle (`exists u in C, |{v in C : u -> v in C}| >= 2`). `lambda(G_R) = max_C rho(A_C)`.
3. **Exact `Fraction` Orbits & SRS-Realizability**: Exhaustive enumeration up to `P_neg_int = 34` (MITM) and `P_rat = 20` (plus `{-1, -5, -17}` exact trace check), verified under both `Regime A` (every orbit state matches an active unguarded DT/DS rule in `R`) and `Regime B` (negative-integer finite approximant executes `>= period` DT/DS steps in `R \ B_rules`).
4. **`H5d` Prediction**: `H5d(R) = True` (`OPEN`) iff there exists an SRS-realizable `neg_int` cycle `O` intersecting a nontrivial SCC `C` of `G_R` with `lambda(C) > 1`; otherwise `H5d(R) = False` (`PROVABLE`).

---

## 2. Regime Coverage & Pre-Registration Invariants

- **Regime 1** (`none_found` / `trivial_1` / `trivial_1_2`, `lambda <= 1.0`, `neg_int = []`, `pos_rat = []`): **`8`** targets (`>= 6` quota; `H5d = PROVABLE`).
- **Regime 2** (`pos_rat` only, `neg_int = []`, `pos_rat != []`, `lambda > 1.0`): **`12`** targets (`>= 10` quota; `H5d = PROVABLE`).
- **Regime 3** (`isolated neg_int`, `neg_int != []`, `H5d = False`): **`8`** targets (`>= 8` quota: `4` with `lambda <= 1.0`, `4` with `lambda > 1.0` disconnected; `H5d = PROVABLE`).
- **Regime 4** (`H5d = True`, non-isolated `neg_int` in `lambda > 1.0` SRS-realizable SCC): **`12`** targets (`>= 12` quota; `H5d = OPEN`).
- **Freshness**: `0` overlap with all 40 Collatz YAH targets (`42S_OBSTRUCTION_SPECTRA.md`) and all 43 Stage 14 `C1-C7` rungs (`ladders.py`); all `40` `forbidden_mod64` signatures pairwise distinct and non-empty.
- **No Low-Complexity Slices**: Every DT/DS rule ends in `>`, contains no `<`, and has `len(lhs) <= 7` (`0` violations).
- **Exact Simulation**: All `40` targets verified via `verify_srs_simulation(..., n_max=500)` (`0` mismatches; max steps seen `220`).

---

## 3. Complete Pre-Registered Target Table (`40` Targets)

| # | Target ID | Reg | Family | Mod | DT/DS Rules Summary | `forbidden_mod64` | Thresholds | `neg_int` | `pos_rat` Summary (`P<=20`) | `lambda` | Isolation | `H5d` Pred |
| ---: | :--- | :---: | :--- | ---: | :--- | :--- | :--- | :--- | :--- | ---: | :--- | :--- |
| 1 | `R1_01_TOdd16_allow_1_3_9` | R1 | `TOdd` | 16 | `f> -> >; fft> -> 0tf>; fftt> -> 0tft>` | `20: 5,7,11,13..61,63` | 20 cls mod64 (5, 7, 11, 13,...,61, 63) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 2 | `R1_02_TOdd32_allow_1_17_27` | R1 | `TOdd` | 32 | `f> -> >; ffft> -> 0ftf>; ttftt> -> 2tfft>` | `26: 3,5,7,9..61,63` | 26 cls mod64 (3, 5, 7, 9,...,61, 63) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 3 | `R1_03_TOdd64_allow_1_19` | R1 | `TOdd` | 64 | `f> -> >; ffffft> -> 0ffftf>; ftfftt> -> 0tttft>` | `30: 3,5,7,9..61,63` | 30 cls mod64 (3, 5, 7, 9,...,61, 63) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 4 | `R1_04_CEven16_allow_2_4` | R1 | `CEven` | 16 | `ftff> -> ftf>; fftf> -> fft>; t> -> 2f>` | `24: 0,6,8,10..60,62` | 24 cls mod64 (0, 6, 8, 10,...,60, 62) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 5 | `R1_05_CEven32_allow_18_24` | R1 | `CEven` | 32 | `ttfff> -> ttff>; tfftf> -> tfft>; t> -> 2f>` | `28: 0,2,4,6..60,62` | 28 cls mod64 (0, 2, 4, 6,...,60, 62) | `[]` | none (0) | 0.0000 | none | **`PROVABLE`** |
| 6 | `R1_06_CEven64_allow_12_24_30` | R1 | `CEven` | 64 | `fttfff> -> fttff>; ffttff> -> ffttf>; fttttf> -> ftttt>; t> -> 2f>` | `29: 0,2,4,6..60,62` | 29 cls mod64 (0, 2, 4, 6,...,60, 62) | `[]` | none (0) | 0.0000 | none | **`PROVABLE`** |
| 7 | `R1_07_S16_allow_1_7` | R1 | `S_sys` | 16 | `ftt> -> 1ft>; fff> -> 0f>` | `24: 3,5,9,11..61,63` | 24 cls mod64 (3, 5, 9, 11,...,61, 63) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 8 | `R1_08_S64_allow_1_39` | R1 | `S_sys` | 64 | `tfftt> -> 1ttft>; fffff> -> 0fff>` | `30: 3,5,7,9..61,63` | 30 cls mod64 (3, 5, 7, 9,...,61, 63) | `[]` | none (0) | 1.0000 | none | **`PROVABLE`** |
| 9 | `R1_09_TOdd16_allow_5_7` | R2 | `TOdd` | 16 | `f> -> >; ftft> -> 1fff>; fttt> -> 1ftt>` | `24: 1,3,9,11..61,63` | 24 cls mod64 (1, 3, 9, 11,...,61, 63) | `[]` | 129: 8/13(p=4), 16/29(p=5), 32/61(p=6) | 1.3803 | none | **`PROVABLE`** |
| 10 | `R1_10_TOdd32_allow_13_17` | R2 | `TOdd` | 32 | `f> -> >; tffft> -> 1tftf>; fttft> -> 1ftff>` | `28: 1,3,5,7..61,63` | 28 cls mod64 (1, 3, 5, 7,...,61, 63) | `[]` | 12: 4/5(p=3), 28/23(p=5), 260/229(p=8) | 1.1939 | none | **`PROVABLE`** |
| 11 | `R1_11_TOdd32_allow_19_21` | R2 | `TOdd` | 32 | `f> -> >; tfftt> -> 1ttft>; tftft> -> 2ffff>` | `28: 1,3,5,7..61,63` | 28 cls mod64 (1, 3, 5, 7,...,61, 63) | `[]` | 64: 16/29(p=5), 32/61(p=6), 64/125(p=7) | 1.3247 | none | **`PROVABLE`** |
| 12 | `R1_12_TOdd64_allow_5_13_37_51` | R2 | `TOdd` | 64 | `f> -> >; ttfftt> -> 2fttft>; fftft> -> 0tfff>; ffttft> -> 0tftff>` | `28: 1,3,7,9..61,63` | 28 cls mod64 (1, 3, 7, 9,...,61, 63) | `[]` | 35: 4/5(p=3), 8/13(p=4), 88/119(p=7) | 1.2763 | none | **`PROVABLE`** |
| 13 | `R1_13_CEven16_allow_0_4_8_10_12` | R2 | `CEven` | 16 | `ff> -> f>; tftf> -> tft>; t> -> 2f>` | `12: 2,6,14,18..54,62` | 12 cls mod64 (2, 6, 14, 18,...,54, 62) | `[]` | 368: 4/5(p=3), 8/13(p=4), 16/29(p=5) | 1.4656 | none | **`PROVABLE`** |
| 14 | `R1_14_CEven32_posrat_11ev` | R2 | `CEven` | 32 | `fff> -> ff>; ftff> -> ftf>; ftf> -> ft>; ffttf> -> fftt>; t> -> 2f>` | `10: 12,14,22,28..60,62` | 10 cls mod64 (12, 14, 22, 28,...,60, 62) | `[]` | 2168: 4/5(p=3), 8/13(p=4), 16/17(p=7) | 1.6180 | none | **`PROVABLE`** |
| 15 | `R1_15_CEven32_posrat_12ev` | R2 | `CEven` | 32 | `ff> -> f>; ffftf> -> ffft>; tftf> -> tft>; tfttf> -> tftt>; t> -> 2f>` | `6,14,18,30,38,46,50,62` | 8 cls mod64 (6, 14, 18, 30,...,50, 62) | `[]` | 4018: 4/5(p=3), 8/13(p=4), 16/17(p=7) | 1.6736 | none | **`PROVABLE`** |
| 16 | `R1_16_CEven64_no_18_50_62_etc` | R2 | `CEven` | 64 | `ff> -> f>; ffftf> -> ffft>; tftf> -> tft>; fttf> -> ftt>; ftttf> -> fttt>; fttttf> -> ftttt>; t> -> 2f>` | `18,50,62` | n>=18:18(m64), n>=50:50(m64), n>=62:62(m64) | `[]` | 23022: 4/5(p=3), 76/5(p=5), 20/7(p=4) | 1.8393 | none | **`PROVABLE`** |
| 17 | `R1_17_S16_allow_3_7_11_13` | R2 | `S_sys` | 16 | `ft> -> 1f>; ftt> -> 1ft>; ttf> -> t>` | `16: 1,5,9,15..57,63` | 16 cls mod64 (1, 5, 9, 15,...,57, 63) | `[]` | 2: 1/5(p=2), 11/7(p=3) | 1.3247 | none | **`PROVABLE`** |
| 18 | `R1_18_S32_allow_3_5_13_17_19` | R2 | `S_sys` | 32 | `fft> -> 0tf>; tfff> -> 1tf>; fftf> -> ff>; fttf> -> ft>` | `22: 1,7,9,11..61,63` | 22 cls mod64 (1, 7, 9, 11,...,61, 63) | `[]` | 1: 1/5(p=2) | 1.4142 | none | **`PROVABLE`** |
| 19 | `R1_19_S64_posrat_6odd` | R2 | `S_sys` | 64 | `fffft> -> 0fftf>; tftft> -> 2ffff>; fffff> -> 0fff>; ttfff> -> 2ftf>; ttftf> -> ttf>; tfttf> -> tft>` | `26: 5,7,9,11..61,63` | 26 cls mod64 (5, 7, 9, 11,...,61, 63) | `[]` | 1: 37/485(p=5) | 1.3247 | none | **`PROVABLE`** |
| 20 | `R1_20_S64_posrat_14odd` | R2 | `S_sys` | 64 | `ffft> -> 0ftf>; fttft> -> 1ftff>; fftt> -> 0tft>; fttt> -> 1ftt>; tffff> -> 1tff>; tfff> -> 1tf>; ttff> -> 2ft>; fftf> -> ff>` | `18: 1,9,11,13..61,63` | 18 cls mod64 (1, 9, 11, 13,...,61, 63) | `[]` | 1: 5/101(p=4) | 1.4656 | none | **`PROVABLE`** |
| 21 | `R1_21_TOdd16_allow_3_15` | R3 | `TOdd` | 16 | `f> -> >; fftt> -> 0tft>; tttt> -> 2ttt>` | `24: 1,5,7,9..59,61` | 24 cls mod64 (1, 5, 7, 9,...,59, 61) | `-1` | none (0) | 1.0000 | isolated | **`PROVABLE`** |
| 22 | `R1_22_TOdd32_iso_neg1` | R3 | `TOdd` | 32 | `f> -> >; fft> -> 0tf>; fftft> -> 0tfff>; fttft> -> 1ftff>; ttt> -> 2tt>` | `12: 3,11,19,21..59,61` | 12 cls mod64 (3, 11, 19, 21,...,59, 61) | `-1` | 368: 4/5(p=3), 8/13(p=4), 28/23(p=5) | 1.4656 | isolated | **`PROVABLE`** |
| 23 | `R1_23_TOdd64_allow_5_17_49_51_63` | R3 | `TOdd` | 64 | `f> -> >; tffft> -> 1tftf>; ttfftt> -> 2fttft>; ffftft> -> 0ftfff>; tttttt> -> 2ttttt>` | `27: 1,3,7,9..59,61` | 27 cls mod64 (1, 3, 7, 9,...,59, 61) | `-1` | 7: 8/13(p=4), 56/55(p=6), 968/997(p=10) | 1.1510 | isolated | **`PROVABLE`** |
| 24 | `R1_24_CEven16_allow_4_6_14` | R3 | `CEven` | 16 | `ftff> -> ftf>; ttf> -> tt>; t> -> 2f>` | `20: 0,2,8,10..58,60` | 20 cls mod64 (0, 2, 8, 10,...,58, 60) | `-1` | none (0) | 1.0000 | isolated | **`PROVABLE`** |
| 25 | `R1_25_CEven32_iso_neg1_lam1` | R3 | `CEven` | 32 | `tffff> -> tfff>; ftfff> -> ftff>; tff> -> tf>; ttftf> -> ttft>; tfttf> -> tftt>; tttf> -> ttt>; t> -> 2f>` | `12: 0,2,6,10..50,56` | 12 cls mod64 (0, 2, 6, 10,...,50, 56) | `-1` | 1: 4/5(p=3) | 1.0000 | isolated | **`PROVABLE`** |
| 26 | `R1_26_CEven64_iso_neg1_no14_46_54` | R3 | `CEven` | 64 | `ff> -> f>; ftf> -> ft>; ffttf> -> fftt>; ftfttf> -> ftftt>; ttttf> -> tttt>; t> -> 2f>` | `14,46,54` | n>=14:14(m64), n>=46:46(m64), n>=54:54(m64) | `-1` | 17504: 4/5(p=3), 58/5(p=5), 20/7(p=4) | 1.8124 | isolated | **`PROVABLE`** |
| 27 | `R1_27_S16_allow_9_11` | R3 | `S_sys` | 16 | `tft> -> 2ff>; tff> -> 1t>` | `24: 1,3,5,7..61,63` | 24 cls mod64 (1, 3, 5, 7,...,61, 63) | `-7,-5` | none (0) | 1.0000 | isolated | **`PROVABLE`** |
| 28 | `R1_28_S32_allow_3_5_13_17_31` | R3 | `S_sys` | 32 | `ffft> -> 0ftf>; tttt> -> 2ttt>; tfff> -> 1tf>; fftf> -> ff>; fttf> -> ft>` | `22: 1,7,9,11..59,61` | 22 cls mod64 (1, 7, 9, 11,...,59, 61) | `-1` | none (0) | 1.2720 | isolated | **`PROVABLE`** |
| 29 | `R1_29_TOdd16_allow_3_7_11_13_15` | R4 | `TOdd` | 16 | `f> -> >; ftt> -> 1ft>; ttft> -> 2tff>; ttt> -> 2tt>` | `12: 1,5,9,17..53,57` | 12 cls mod64 (1, 5, 9, 17,...,53, 57) | `-1` | 222: 4/5(p=3), 76/5(p=5), 20/7(p=4) | 1.4656 | non-isolated | **`OPEN`** |
| 30 | `R1_30_TOdd32_noniso_neg1_10` | R4 | `TOdd` | 32 | `f> -> >; fft> -> 0tf>; ftt> -> 1ft>; fttft> -> 1ftff>; ttttt> -> 2tttt>` | `12: 5,7,15,21..55,61` | 12 cls mod64 (5, 7, 15, 21,...,55, 61) | `-1,-10` | 707: 4/5(p=3), 58/5(p=5), 842/13(p=8) | 1.5214 | non-isolated | **`OPEN`** |
| 31 | `R1_31_TOdd64_no_25_41_57` | R4 | `TOdd` | 64 | `f> -> >; ffft> -> 0ftf>; fftfft> -> 0ftttf>; ftt> -> 1ft>; tft> -> 2ff>; ttt> -> 2tt>` | `25,41,57` | n>=25:25(m64), n>=41:41(m64), n>=57:57(m64) | `-1,-136` | 40930: 4/5(p=3), 76/5(p=5), 20/7(p=4) | 1.9016 | non-isolated | **`OPEN`** |
| 32 | `R1_32_TOdd64_no_31_47_63` | R4 | `TOdd` | 64 | `f> -> >; fft> -> 0tf>; ftt> -> 1ft>; tft> -> 2ff>; fttt> -> 1ftt>; fftttt> -> 0tfttt>` | `31,47,63` | n>=31:31(m64), n>=47:47(m64), n>=63:63(m64) | `-10` | 66201: 4/5(p=3), 58/5(p=5), 76/5(p=5) | 1.9479 | non-isolated | **`OPEN`** |
| 33 | `R1_33_CEven16_allow_2_4_6_10_12` | R4 | `CEven` | 16 | `tff> -> tf>; ftf> -> ft>; fttf> -> ftt>; t> -> 2f>` | `12: 0,8,14,16..56,62` | 12 cls mod64 (0, 8, 14, 16,...,56, 62) | `-10` | 56: 58/5(p=5), 842/13(p=8), 286/47(p=7) | 1.3247 | non-isolated | **`OPEN`** |
| 34 | `R1_34_CEven32_noniso_neg1_10` | R4 | `CEven` | 32 | `ftfff> -> ftff>; tff> -> tf>; tf> -> t>; t> -> 2f>` | `0,16,24,32,48,56` | n>=64:0(m64), n>=16:16(m64), n>=24:24(m64), n>=32:32(m64), n>=48:48(m64), n>=56:56(m64) | `-1,-10` | 2993: 4/5(p=3), 58/5(p=5), 1364/13(p=8) | 1.7221 | non-isolated | **`OPEN`** |
| 35 | `R1_35_CEven64_noniso_neg1_10` | R4 | `CEven` | 64 | `ffffff> -> fffff>; tffff> -> tfff>; ftfff> -> ftff>; tff> -> tf>; tf> -> t>; t> -> 2f>` | `24,32,56` | n>=24:24(m64), n>=32:32(m64), n>=56:56(m64) | `-1,-10` | 7891: 4/5(p=3), 58/5(p=5), 8/13(p=4) | 1.7785 | non-isolated | **`OPEN`** |
| 36 | `R1_36_CEven64_noniso_neg1_10_136` | R4 | `CEven` | 64 | `ff> -> f>; fftf> -> fft>; fftftf> -> fftft>; fttftf> -> fttft>; ttf> -> tt>; t> -> 2f>` | `42,58` | n>=42:42(m64), n>=58:58(m64) | `-1,-10,-136` | 16567: 4/5(p=3), 58/5(p=5), 8/13(p=4) | 1.8393 | non-isolated | **`OPEN`** |
| 37 | `R1_37_S16_allow_7_9_11` | R4 | `S_sys` | 16 | `tft> -> 2ff>; ftt> -> 1ft>; tff> -> 1t>` | `20: 1,3,5,13..61,63` | 20 cls mod64 (1, 3, 5, 13,...,61, 63) | `-7,-5` | none (0) | 1.3247 | non-isolated | **`OPEN`** |
| 38 | `R1_38_S32_allow_7_9_19_25_27` | R4 | `S_sys` | 32 | `tfft> -> 1ttf>; ttft> -> 2tff>; fftt> -> 0tft>; tff> -> 1t>` | `22: 1,3,5,11..61,63` | 22 cls mod64 (1, 3, 5, 11,...,61, 63) | `-7,-5` | none (0) | 1.3247 | non-isolated | **`OPEN`** |
| 39 | `R1_39_S32_allow_3_5_9_25_27_31` | R4 | `S_sys` | 32 | `ffft> -> 0ftf>; ttft> -> 2tff>; tttt> -> 2ttt>; tff> -> 1t>; fftf> -> ff>` | `20: 1,7,11,13..55,61` | 20 cls mod64 (1, 7, 11, 13,...,55, 61) | `-1,-7,-5` | 8: 11/35(p=5), 1007/1319(p=7), 13159/9823(p=9) | 1.3247 | non-isolated | **`OPEN`** |
| 40 | `R1_40_S64_noniso_neg7` | R4 | `S_sys` | 64 | `tft> -> 2ff>; ttftt> -> 2tfft>; fttt> -> 1ftt>; tffff> -> 1tff>; ttfff> -> 2ftf>; tftff> -> 1ttt>; ttff> -> 2ft>; ffttf> -> fft>` | `19: 1,3,5,7..61,63` | 19 cls mod64 (1, 3, 5, 7,...,61, 63) | `-7,-5` | 2: 37/5(p=3), 557/13(p=5) | 1.3247 | non-isolated | **`OPEN`** |

---

## 4. Fixed Equal-Budget Solver Portfolio (`SPEC.md §2.4`)

Every target receives the **exact same fixed CPU budget** `B_cpu = 120.0 s` measured per target via `psutil` process-tree `cpu_sec` (`workers = 1` per target; up to `10 <= 14` targets run concurrently in a worker pool, bounding each solver call by `min(step_cap, max(1.0, B_cpu - used_cpu_sec))` and stopping once `used_cpu_sec >= 120.0 s`). Stopping occurs ONLY upon full chained **`PROVED`** (`remaining_strict == 0` AND independent `checker`/`r3_checker` chain verification; partial peels do NOT count as `PROVED`).

Portfolio order (identical across all 40 targets):
1. `marktop_arctic_rel_b (d=3, b=4)` (`split_b_rules_first` + `marktop`, `10.0 s` CPU cap);
2. `dp + top + weak arctic (d=2, b=4)` and `(d=3, b=4)` (`10.0 s` CPU cap each, `20.0 s` total);
3. `arctic (d=3, b=4, rev=True/False)` and `natural (d=3, b=3, rev=True/False)` (`10.0 s` CPU cap each, `40.0 s` total);
4. `mod_m=8` semantic `arctic (d=3, b=3, rev=True)` (`20.0 s` CPU cap);
5. `block_tri_arctic_int_rel (d=8, b=3)` (remaining `B_cpu - used_cpu_sec` budget, guaranteeing `>= 30.0 s` whenever Steps 1-4 fail).

---

## 5. Pre-Registered Confusion-Matrix & Survival / Graveyard Rules

- **Binary Classification (`Positive = OPEN`, `Negative = PROVABLE`)**:
  - `TP`: `H5d = OPEN` and NOT `PROVED` within `120.0 s` CPU budget;
  - `FP`: `H5d = OPEN` and `PROVED` within `120.0 s` CPU budget;
  - `TN`: `H5d = PROVABLE` and `PROVED` within `120.0 s` CPU budget;
  - `FN`: `H5d = PROVABLE` and NOT `PROVED` within `120.0 s` CPU budget.
- **Reported Metrics (`43R_H5D_OUT_OF_SAMPLE.md`)**: (a) raw `SAT-within-budget` vs `PROVED` vs `open` breakdown, (b) accuracy, sensitivity, specificity, MCC, and two-sided Fisher's exact test `p`-value, and (c) per-regime breakdown (Regime 1, Regime 2 `pos_rat, lambda > 1, neg=[]`, Regime 3 isolated `neg_int`, Regime 4 `H5d = True`).
- **Pre-Registered Decision Rule**:
  - **Survives**: `FP == 0` AND overall accuracy `>= 90%` (`FN` rate `<= 10%`, Fisher exact `p < 0.001`) -> promote `H5d` to `[CONJECTURE]` in `theory/43R_H5D_OUT_OF_SAMPLE.md` and `theory/39_CLAIMS_LEDGER.md`.
  - **Fails**: `FP > 0` OR overall accuracy `< 90%` -> `H5d` fails as a provable/open equivalence separator and is recorded with exact counterexamples in `theory/graveyard.md` (while noting accurately whether `FP == 0` still holds as a one-sided necessary/sufficient obstruction).
