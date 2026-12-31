# Stage 15 R4 Campaign Runlog (`SPEC.md §5, §6.5`)

- **UTC Wall Span**: `2026-12-07T11:10:06Z` .. `2026-12-07T14:10:22Z` (`10816.000 s`)
- **Concurrency (`workers`)**: `10` (physical cores: `14`)
- **Measured Process CPU (`cpu_sec`)**: `46719.795 s`
- **Worker Seconds (`sum(time_sec)`)**: `47423.897 s`
- **Single-Instance Continuous Depth**: `>=1800s`: `13`, `>=7200s`: `4`
- **Max / Median Call Wall (`s`)**: `7800.720` / `1838.345`

| run_id | timestamp | system | method | d | b | solver | time_sec | status | notes | start_ts | end_ts | cpu_sec | workers |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | :--- | :--- | :--- | :--- | ---: | ---: |
| 61fbe1e0fb | 2026-12-07T11:10:06Z | C6_L3_S_without_0_and_31m32:R4_2H_01_e0 | B3_vec(d=4,b=4,r2=True) | 4 | 4 | z3 | 7800.720 | TIMEOUT | z3 unknown | 2026-12-07T11:10:06Z | 2026-12-07T13:20:06Z | 7688.797 | 10 |
| 16da173f14 | 2026-12-07T11:10:06Z | C1_L4_TOdd8_no1:R4_2H_02_e0 | B1_alg(mL=12,kR=2,arctic) | 5 | 4 | cadical195 | 49.603 | TIMEOUT | matrix cert did not lift across all (qL, qR) states | 2026-12-07T11:10:06Z | 2026-12-07T11:10:55Z | 49.391 | 10 |
| 25d6a45248 | 2026-12-07T11:10:06Z | T_rules:R4_2H_03_e0 | B2_lex(arctic_int,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical195 | 4.189 | UNSAT |  | 2026-12-07T11:10:06Z | 2026-12-07T11:10:10Z | 4.219 | 10 |
| 62c81305ae | 2026-12-07T11:10:06Z | T_rules:R4_2H_04_e0 | B3_vec(d=4,b=4,r2=True) | 4 | 4 | z3 | 7800.416 | TIMEOUT | z3 unknown | 2026-12-07T11:10:06Z | 2026-12-07T13:20:06Z | 7690.937 | 10 |
| 92080d671d | 2026-12-07T11:10:06Z | C6_L3_S_without_0_and_31m32:R4_30M_01_e0 | B1_alg(mL=10,kR=2,arctic+relB) | 4 | 4 | cadical195 | 1844.991 | TIMEOUT | cadical195 timeout | 2026-12-07T11:10:06Z | 2026-12-07T11:40:51Z | 1814.312 | 10 |
| c1929d56e1 | 2026-12-07T11:10:06Z | C6_L3_S_without_0_and_31m32:R4_30M_02_e0 | B2_lex(arctic_int,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical153 | 5.336 | UNSAT |  | 2026-12-07T11:10:06Z | 2026-12-07T11:10:11Z | 5.312 | 10 |
| 2e06954f2a | 2026-12-07T11:10:06Z | C6_L3b_S_without_0_and_63m64:R4_30M_03_e0 | B1_alg(mL=10,kR=2,arctic+relB) | 4 | 4 | cadical153 | 1845.384 | TIMEOUT | cadical153 timeout | 2026-12-07T11:10:06Z | 2026-12-07T11:40:51Z | 1816.500 | 10 |
| 8e479e1afb | 2026-12-07T11:10:06Z | C6_L3b_S_without_0_and_63m64:R4_30M_04_e0 | B3_vec(d=4,b=4,r2=True) | 4 | 4 | z3 | 2000.725 | TIMEOUT | z3 unknown | 2026-12-07T11:10:06Z | 2026-12-07T11:43:26Z | 1966.172 | 10 |
| e16d6679d4 | 2026-12-07T11:10:06Z | C6_L4_S_without_0:R4_30M_05_e0 | B2_lex(arctic_int,d1=4x4,d2=5x4+auto) | 5 | 4 | maplechrono | 28.825 | UNSAT |  | 2026-12-07T11:10:06Z | 2026-12-07T11:10:34Z | 28.453 | 10 |
| c34251aa26 | 2026-12-07T11:10:06Z | C6_L4_S_without_0:R4_30M_06_e0 | B3_vec(d=4,b=4,r2=True) | 4 | 4 | z3 | 2000.497 | TIMEOUT | z3 unknown | 2026-12-07T11:10:06Z | 2026-12-07T11:43:26Z | 1966.328 | 10 |
| c25689be54 | 2026-12-07T11:10:10Z | T_rules:R4_2H_03_e1 | B2_lex(natural,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical195 | 7307.311 | TIMEOUT | cadical195 timeout | 2026-12-07T11:10:10Z | 2026-12-07T13:11:57Z | 7203.484 | 10 |
| 3dac11417b | 2026-12-07T11:10:11Z | C6_L3_S_without_0_and_31m32:R4_30M_02_e1 | B2_lex(natural,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical195 | 1834.096 | TIMEOUT | cadical195 timeout | 2026-12-07T11:10:11Z | 2026-12-07T11:40:45Z | 1805.125 | 10 |
| 685c25c5ee | 2026-12-07T11:10:35Z | C6_L4_S_without_0:R4_30M_05_e1 | B2_lex(natural,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical195 | 1834.952 | TIMEOUT | cadical195 timeout | 2026-12-07T11:10:35Z | 2026-12-07T11:41:10Z | 1804.250 | 10 |
| 39bbf38f3b | 2026-12-07T11:10:56Z | C1_L4_TOdd8_no1:R4_2H_02_e1 | B1_alg(mL=16,kR=2,arctic+relB+trL) | 4 | 4 | cadical195 | 7327.615 | TIMEOUT | cadical195 timeout | 2026-12-07T11:10:56Z | 2026-12-07T13:13:03Z | 7222.062 | 10 |
| f7c7231387 | 2026-12-07T11:40:45Z | C1_L4_TOdd8_no1:R4_30M_07_e0 | B3_vec(d=4,b=4,r2=True) | 4 | 4 | z3 | 2000.779 | TIMEOUT | z3 unknown | 2026-12-07T11:40:45Z | 2026-12-07T12:14:06Z | 1970.375 | 10 |
| a5fff81c52 | 2026-12-07T11:40:52Z | C3_L4_TOdd8_no5:R4_30M_09_e0 | B2_lex(arctic_int,d1=4x4,d2=5x4+auto) | 5 | 4 | mergesat3 | 10.245 | UNSAT |  | 2026-12-07T11:40:52Z | 2026-12-07T11:41:02Z | 10.125 | 10 |
| 026903d145 | 2026-12-07T11:41:02Z | C3_L4_TOdd8_no5:R4_30M_09_e1 | B2_lex(natural,d1=4x4,d2=5x4+auto) | 5 | 4 | cadical195 | 1834.978 | TIMEOUT | cadical195 timeout | 2026-12-07T11:41:02Z | 2026-12-07T12:11:37Z | 1807.688 | 10 |
| 3212a3f031 | 2026-12-07T13:38:47Z | C3_L4_TOdd8_no5:R4_30M_08_e0 | B1_alg(mL=12,kR=2,arctic) | 5 | 4 | cadical195 | 54.890 | TIMEOUT | matrix cert did not lift across all (qL, qR) states | 2026-12-07T13:38:47Z | 2026-12-07T13:39:42Z | 54.609 | 1 |
| 73cd65aa4f | 2026-12-07T13:39:44Z | C3_L4_TOdd8_no5:R4_30M_08_e1 | B1_alg(mL=16,kR=2,arctic+relB+trL) | 4 | 4 | cadical195 | 1838.345 | TIMEOUT | cadical195 timeout | 2026-12-07T13:39:44Z | 2026-12-07T14:10:22Z | 1811.656 | 1 |
