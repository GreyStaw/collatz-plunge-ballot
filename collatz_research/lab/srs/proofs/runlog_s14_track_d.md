# Stage 14 Track D Runlog (Left-Finiteness & Forced-Weak `◁` Analysis)

- **UTC Wall-Clock Span**: `2026-12-07T01:25:47Z` .. `2026-12-07T02:28:34Z` (`3767.393 s`)
- **Concurrency (`workers`)**: `4` (physical cores: `14`)
- **Measured Process CPU Time (`cpu_sec`)**: `14393.966 s`
- **Worker Seconds (`sum(time_sec)`)**: `14788.091 s`
- **Per-Call Time (`max / median`)**: `304.760 s` / `0.496 s`
- **Call Verdicts (`403` calls)**: `{'SAT': 239, 'UNSAT': 124, 'TIMEOUT': 40, 'ERROR': 0}`

## 1. Stage 13 Certificate Inspection Summary

| Target | Proof Mode | Strict `B_lmark` | Strict `DT` | Strict `A` |
| :--- | :--- | ---: | ---: | ---: |
| TOdd8_no1_7 | dp | 8 | 4 | 6 |
| S_without_3 | decomposed_rel_B_over_DA | 3 | 3 | 5 |
| S_without_8 | decomposed_rel_D_over_X | 3 | 3 | 5 |

## 2. Forced-Weak `◁` Experiment Summary

| Target | Mode | Configs | All Non-B Peeled | Partial/Full SAT | UNSAT | TIMEOUT | ERROR |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| S_without_3 | dp_weak_lmark | 36 | 13 | 14 | 13 | 9 | 0 |
| S_without_3 | rel_no_b | 36 | 0 | 4 | 28 | 4 | 0 |
| S_without_8 | dp_weak_lmark | 36 | 20 | 20 | 12 | 4 | 0 |
| S_without_8 | rel_no_b | 36 | 0 | 6 | 26 | 4 | 0 |
| TOdd8_no1_7 | dp_weak_lmark | 36 | 19 | 35 | 1 | 0 | 0 |
| TOdd8_no1_7 | rel_no_b | 36 | 0 | 0 | 29 | 7 | 0 |

## 3. Solver Call Log

| run_id | timestamp | system | method | d | b | solver | time_sec | status | notes | start_ts | end_ts | cpu_sec | workers |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | :--- | :--- | :--- | :--- | ---: | ---: |
| 7d343c86ed | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.033 | UNSAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| e5d950a007 | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.032 | SAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| a14c238142 | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.119 | UNSAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.078 | 1 |
| 0c249c51ed | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.062 | SAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.031 | 1 |
| 9604608cf4 | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.433 | UNSAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:06Z | 0.328 | 1 |
| fd420ebd09 | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.081 | SAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:06Z | 0.031 | 1 |
| 640e762239 | 2026-12-07T01:54:07Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.711 | UNSAT |  | 2026-12-07T01:54:07Z | 2026-12-07T01:54:07Z | 0.609 | 1 |
| 9694c6bbe7 | 2026-12-07T01:54:08Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.130 | SAT |  | 2026-12-07T01:54:08Z | 2026-12-07T01:54:08Z | 0.031 | 1 |
| fbadf38dc9 | 2026-12-07T01:54:10Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 1.151 | UNSAT |  | 2026-12-07T01:54:09Z | 2026-12-07T01:54:10Z | 1.047 | 1 |
| 24652d397d | 2026-12-07T01:54:11Z | S_without_3 | dp_weak_lmark:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.196 | SAT |  | 2026-12-07T01:54:11Z | 2026-12-07T01:54:11Z | 0.047 | 1 |
| 2b862cbbb6 | 2026-12-07T01:59:37Z | S_without_3 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 284.215 | UNSAT |  | 2026-12-07T01:54:53Z | 2026-12-07T01:59:37Z | 279.688 | 1 |
| 0f74da8da2 | 2026-12-07T01:59:27Z | S_without_3 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 192.005 | SAT |  | 2026-12-07T01:56:15Z | 2026-12-07T01:59:27Z | 189.062 | 1 |
| c3f595cf93 | 2026-12-07T01:59:28Z | S_without_3 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.734 | SAT |  | 2026-12-07T01:59:27Z | 2026-12-07T01:59:28Z | 0.156 | 1 |
| a1bb0cbc8a | 2026-12-07T01:59:45Z | S_without_3 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 16.596 | SAT |  | 2026-12-07T01:59:28Z | 2026-12-07T01:59:45Z | 15.828 | 1 |
| c948069952 | 2026-12-07T01:59:51Z | S_without_3 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 6.037 | SAT |  | 2026-12-07T01:59:45Z | 2026-12-07T01:59:51Z | 5.484 | 1 |
| a32130b065 | 2026-12-07T02:04:39Z | S_without_3 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 302.299 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:59:37Z | 2026-12-07T02:04:39Z | 297.156 | 1 |
| 244360473a | 2026-12-07T01:59:53Z | S_without_3 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 1.873 | UNSAT |  | 2026-12-07T01:59:51Z | 2026-12-07T01:59:53Z | 1.703 | 1 |
| bb1e3b14de | 2026-12-07T02:04:53Z | S_without_3 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 300.634 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:59:53Z | 2026-12-07T02:04:53Z | 296.188 | 1 |
| 03ff5172cc | 2026-12-07T02:05:02Z | S_without_3 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 302.036 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:00:00Z | 2026-12-07T02:05:02Z | 296.562 | 1 |
| 8d94c36555 | 2026-12-07T02:06:47Z | S_without_3 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 304.760 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:01:42Z | 2026-12-07T02:06:47Z | 297.266 | 1 |
| 3a418b9567 | 2026-12-07T02:05:01Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 7.448 | SAT |  | 2026-12-07T02:04:53Z | 2026-12-07T02:05:01Z | 7.141 | 1 |
| b49a6f7776 | 2026-12-07T02:05:01Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.244 | SAT |  | 2026-12-07T02:05:01Z | 2026-12-07T02:05:01Z | 0.062 | 1 |
| 2bf9e5e074 | 2026-12-07T02:05:16Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 14.836 | SAT |  | 2026-12-07T02:05:01Z | 2026-12-07T02:05:16Z | 14.500 | 1 |
| ef6a227d85 | 2026-12-07T02:05:26Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 9.799 | SAT |  | 2026-12-07T02:05:16Z | 2026-12-07T02:05:26Z | 9.562 | 1 |
| a8ba8619a5 | 2026-12-07T02:08:04Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 77.206 | SAT |  | 2026-12-07T02:06:47Z | 2026-12-07T02:08:04Z | 76.188 | 1 |
| 9d32537866 | 2026-12-07T02:08:55Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 50.461 | SAT |  | 2026-12-07T02:08:04Z | 2026-12-07T02:08:55Z | 49.641 | 1 |
| f0042baef9 | 2026-12-07T02:09:35Z | S_without_3 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 39.726 | SAT |  | 2026-12-07T02:08:55Z | 2026-12-07T02:09:35Z | 39.094 | 1 |
| 89c3b90b3e | 2026-12-07T02:08:31Z | S_without_3 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 209.541 | SAT |  | 2026-12-07T02:05:02Z | 2026-12-07T02:08:31Z | 206.953 | 1 |
| 4f3165703e | 2026-12-07T02:08:32Z | S_without_3 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 0.649 | SAT |  | 2026-12-07T02:08:31Z | 2026-12-07T02:08:32Z | 0.141 | 1 |
| b4970acf73 | 2026-12-07T02:10:02Z | S_without_3 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 90.402 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:08:32Z | 2026-12-07T02:10:02Z | 89.109 | 1 |
| d76b73bd62 | 2026-12-07T02:14:36Z | S_without_3 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 301.239 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:09:35Z | 2026-12-07T02:14:36Z | 296.953 | 1 |
| 6a88aebacb | 2026-12-07T02:09:40Z | S_without_3 | dp_weak_lmark:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.312 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:04:39Z | 2026-12-07T02:09:40Z | 296.781 | 1 |
| 3df2837967 | 2026-12-07T02:10:26Z | S_without_3 | dp_weak_lmark:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.518 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:05:26Z | 2026-12-07T02:10:26Z | 296.938 | 1 |
| bceb14ec25 | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.031 | UNSAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| 600f9911ef | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.036 | SAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| 9ce31c889b | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.035 | SAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| 1b7e162e4c | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.033 | SAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| 498b855ac3 | 2026-12-07T01:54:04Z | S_without_3 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.030 | SAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:04Z | 0.016 | 1 |
| 026f454382 | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.082 | UNSAT |  | 2026-12-07T01:54:04Z | 2026-12-07T01:54:05Z | 0.047 | 1 |
| 17df16858a | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.042 | SAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.016 | 1 |
| 5cb36cbe8e | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.043 | SAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.016 | 1 |
| 32dcc9cdbb | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.038 | SAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.016 | 1 |
| cb0db91000 | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.054 | SAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.016 | 1 |
| 53d5a9334c | 2026-12-07T01:54:05Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.172 | UNSAT |  | 2026-12-07T01:54:05Z | 2026-12-07T01:54:05Z | 0.094 | 1 |
| ed1e22911b | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.090 | SAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:06Z | 0.031 | 1 |
| 67e6adb254 | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.112 | SAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:06Z | 0.031 | 1 |
| c628661ebb | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.091 | SAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:06Z | 0.031 | 1 |
| d0d5f190e4 | 2026-12-07T01:54:06Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.103 | SAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:06Z | 0.016 | 1 |
| b72ad7c038 | 2026-12-07T01:54:07Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.310 | UNSAT |  | 2026-12-07T01:54:06Z | 2026-12-07T01:54:07Z | 0.219 | 1 |
| 3648ec9391 | 2026-12-07T01:54:08Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.117 | SAT |  | 2026-12-07T01:54:07Z | 2026-12-07T01:54:08Z | 0.031 | 1 |
| c052292919 | 2026-12-07T01:54:08Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.126 | SAT |  | 2026-12-07T01:54:08Z | 2026-12-07T01:54:08Z | 0.031 | 1 |
| 339900f52c | 2026-12-07T01:54:08Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.134 | SAT |  | 2026-12-07T01:54:08Z | 2026-12-07T01:54:08Z | 0.031 | 1 |
| 78e80d70c5 | 2026-12-07T01:54:08Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.105 | SAT |  | 2026-12-07T01:54:08Z | 2026-12-07T01:54:08Z | 0.031 | 1 |
| bb5559d396 | 2026-12-07T01:54:09Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.803 | UNSAT |  | 2026-12-07T01:54:08Z | 2026-12-07T01:54:09Z | 0.719 | 1 |
| 082eff842c | 2026-12-07T01:54:10Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.126 | SAT |  | 2026-12-07T01:54:10Z | 2026-12-07T01:54:10Z | 0.031 | 1 |
| 315a093204 | 2026-12-07T01:54:10Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.109 | SAT |  | 2026-12-07T01:54:10Z | 2026-12-07T01:54:10Z | 0.031 | 1 |
| 37e03ce9b8 | 2026-12-07T01:54:11Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.121 | SAT |  | 2026-12-07T01:54:10Z | 2026-12-07T01:54:11Z | 0.047 | 1 |
| 103b52228a | 2026-12-07T01:54:11Z | S_without_3 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.144 | SAT |  | 2026-12-07T01:54:11Z | 2026-12-07T01:54:11Z | 0.031 | 1 |
| 174cc9131f | 2026-12-07T01:54:53Z | S_without_3 | dp_weak_lmark:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 41.828 | UNSAT |  | 2026-12-07T01:54:11Z | 2026-12-07T01:54:53Z | 41.031 | 1 |
| e531cd5cad | 2026-12-07T02:00:00Z | S_without_3 | dp_weak_lmark:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 301.375 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:54:58Z | 2026-12-07T02:00:00Z | 296.375 | 1 |
| cd91d90f4a | 2026-12-07T02:01:42Z | S_without_3 | dp_weak_lmark:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 302.394 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:56:40Z | 2026-12-07T02:01:42Z | 297.031 | 1 |
| fdf75ca2bb | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.024 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 8dd0ced027 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.021 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 2ce7c0d5b6 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.038 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 530a90c2ab | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.041 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| d722640c41 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.073 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.047 | 1 |
| 11d383c472 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.095 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.062 | 1 |
| 52db10a3ac | 2026-12-07T01:42:15Z | S_without_3 | rel_no_b:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.116 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:15Z | 0.078 | 1 |
| 0486a97ab5 | 2026-12-07T01:42:15Z | S_without_3 | rel_no_b:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.175 | UNSAT |  | 2026-12-07T01:42:15Z | 2026-12-07T01:42:15Z | 0.141 | 1 |
| eeef80183f | 2026-12-07T01:42:15Z | S_without_3 | rel_no_b:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.238 | UNSAT |  | 2026-12-07T01:42:15Z | 2026-12-07T01:42:15Z | 0.203 | 1 |
| 79db121ca6 | 2026-12-07T01:42:16Z | S_without_3 | rel_no_b:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.287 | UNSAT |  | 2026-12-07T01:42:16Z | 2026-12-07T01:42:16Z | 0.234 | 1 |
| 7f4c4b287a | 2026-12-07T01:43:08Z | S_without_3 | rel_no_b:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 48.584 | UNSAT |  | 2026-12-07T01:42:19Z | 2026-12-07T01:43:08Z | 47.953 | 1 |
| 83609d0066 | 2026-12-07T01:44:13Z | S_without_3 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 13.297 | SAT |  | 2026-12-07T01:43:59Z | 2026-12-07T01:44:13Z | 12.969 | 1 |
| 385175a246 | 2026-12-07T01:49:00Z | S_without_3 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 287.059 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:44:13Z | 2026-12-07T01:49:00Z | 282.719 | 1 |
| 44418190df | 2026-12-07T01:46:21Z | S_without_3 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 7.155 | SAT |  | 2026-12-07T01:46:14Z | 2026-12-07T01:46:21Z | 6.328 | 1 |
| be8530667d | 2026-12-07T01:51:15Z | S_without_3 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 293.783 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:46:21Z | 2026-12-07T01:51:15Z | 289.422 | 1 |
| 75f8b9a968 | 2026-12-07T01:48:09Z | S_without_3 | rel_no_b:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.161 | UNSAT |  | 2026-12-07T01:48:08Z | 2026-12-07T01:48:09Z | 0.109 | 1 |
| 051948b2ad | 2026-12-07T01:51:38Z | S_without_3 | rel_no_b:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 209.419 | UNSAT |  | 2026-12-07T01:48:09Z | 2026-12-07T01:51:38Z | 206.641 | 1 |
| db3c9cc66a | 2026-12-07T01:49:37Z | S_without_3 | rel_no_b:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 37.248 | SAT |  | 2026-12-07T01:49:00Z | 2026-12-07T01:49:37Z | 35.875 | 1 |
| dca3c36be0 | 2026-12-07T01:54:01Z | S_without_3 | rel_no_b:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 263.865 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:49:37Z | 2026-12-07T01:54:01Z | 259.422 | 1 |
| 95b6ea6677 | 2026-12-07T01:50:19Z | S_without_3 | rel_no_b:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 23.451 | SAT |  | 2026-12-07T01:49:56Z | 2026-12-07T01:50:19Z | 21.203 | 1 |
| a4b3f64f43 | 2026-12-07T01:54:58Z | S_without_3 | rel_no_b:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 278.767 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:50:19Z | 2026-12-07T01:54:58Z | 273.562 | 1 |
| 0979ca5f4b | 2026-12-07T01:51:38Z | S_without_3 | rel_no_b:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.263 | UNSAT |  | 2026-12-07T01:51:38Z | 2026-12-07T01:51:38Z | 0.172 | 1 |
| 6b8819a7fd | 2026-12-07T01:54:01Z | S_without_3 | rel_no_b:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.590 | UNSAT |  | 2026-12-07T01:54:01Z | 2026-12-07T01:54:01Z | 0.391 | 1 |
| 31590c8e06 | 2026-12-07T01:51:39Z | S_without_3 | rel_no_b:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.176 | UNSAT |  | 2026-12-07T01:51:38Z | 2026-12-07T01:51:39Z | 0.922 | 1 |
| c3b8cd8eb5 | 2026-12-07T01:54:04Z | S_without_3 | rel_no_b:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 2.694 | UNSAT |  | 2026-12-07T01:54:01Z | 2026-12-07T01:54:04Z | 2.031 | 1 |
| 9a1acc6486 | 2026-12-07T01:56:15Z | S_without_3 | rel_no_b:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.393 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:51:15Z | 2026-12-07T01:56:15Z | 296.109 | 1 |
| 1f024ab7af | 2026-12-07T01:56:40Z | S_without_3 | rel_no_b:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.448 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:51:40Z | 2026-12-07T01:56:40Z | 295.703 | 1 |
| 1a77939a34 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.021 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 16e962599c | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.021 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.000 | 1 |
| 0420d2c356 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.043 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 71cba4daab | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.036 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| c1661a956e | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.051 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.016 | 1 |
| 4c0cfa11a7 | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.070 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.031 | 1 |
| 0d301e315d | 2026-12-07T01:42:14Z | S_without_3 | rel_no_b:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.122 | UNSAT |  | 2026-12-07T01:42:14Z | 2026-12-07T01:42:14Z | 0.078 | 1 |
| 2d6b29d754 | 2026-12-07T01:42:15Z | S_without_3 | rel_no_b:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.109 | UNSAT |  | 2026-12-07T01:42:15Z | 2026-12-07T01:42:15Z | 0.078 | 1 |
| a5228b2152 | 2026-12-07T01:42:15Z | S_without_3 | rel_no_b:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.164 | UNSAT |  | 2026-12-07T01:42:15Z | 2026-12-07T01:42:15Z | 0.109 | 1 |
| 778d5b9e59 | 2026-12-07T01:42:16Z | S_without_3 | rel_no_b:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.178 | UNSAT |  | 2026-12-07T01:42:15Z | 2026-12-07T01:42:16Z | 0.125 | 1 |
| 7eb8027cbd | 2026-12-07T01:42:19Z | S_without_3 | rel_no_b:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 3.455 | UNSAT |  | 2026-12-07T01:42:16Z | 2026-12-07T01:42:19Z | 3.359 | 1 |
| aab7e21a12 | 2026-12-07T01:48:08Z | S_without_3 | rel_no_b:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.476 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:43:08Z | 2026-12-07T01:48:08Z | 295.641 | 1 |
| 3c4cab2b1c | 2026-12-07T01:49:56Z | S_without_3 | rel_no_b:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 301.226 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:44:55Z | 2026-12-07T01:49:56Z | 296.203 | 1 |
| 5a4485d13c | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.019 | UNSAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.000 | 1 |
| afbf539a2e | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.020 | SAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.000 | 1 |
| 449c4ef3bf | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.108 | UNSAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.062 | 1 |
| 080687094c | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.045 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.031 | 1 |
| 5a63eb66f3 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.254 | UNSAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.203 | 1 |
| 4cbbc9a5aa | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.064 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| f7f179f634 | 2026-12-07T02:20:03Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.519 | UNSAT |  | 2026-12-07T02:20:03Z | 2026-12-07T02:20:03Z | 0.469 | 1 |
| 09ac4fe689 | 2026-12-07T02:20:04Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.066 | SAT |  | 2026-12-07T02:20:04Z | 2026-12-07T02:20:04Z | 0.000 | 1 |
| b80ad81057 | 2026-12-07T02:20:05Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.903 | UNSAT |  | 2026-12-07T02:20:04Z | 2026-12-07T02:20:05Z | 0.828 | 1 |
| 54c22d2c2b | 2026-12-07T02:20:06Z | S_without_8 | dp_weak_lmark:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.127 | SAT |  | 2026-12-07T02:20:06Z | 2026-12-07T02:20:06Z | 0.031 | 1 |
| 5602a3280f | 2026-12-07T02:20:11Z | S_without_8 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 1.414 | SAT |  | 2026-12-07T02:20:09Z | 2026-12-07T02:20:11Z | 1.281 | 1 |
| 3508e5a2a2 | 2026-12-07T02:20:12Z | S_without_8 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 0.946 | SAT |  | 2026-12-07T02:20:11Z | 2026-12-07T02:20:12Z | 0.828 | 1 |
| 3eb7a2bf59 | 2026-12-07T02:20:35Z | S_without_8 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 7.160 | SAT |  | 2026-12-07T02:20:27Z | 2026-12-07T02:20:35Z | 6.625 | 1 |
| fc2ff8287e | 2026-12-07T02:20:35Z | S_without_8 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.548 | SAT |  | 2026-12-07T02:20:35Z | 2026-12-07T02:20:35Z | 0.188 | 1 |
| ecf8afa866 | 2026-12-07T02:20:36Z | S_without_8 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.543 | SAT |  | 2026-12-07T02:20:35Z | 2026-12-07T02:20:36Z | 0.109 | 1 |
| 10c79742f1 | 2026-12-07T02:20:36Z | S_without_8 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.496 | SAT |  | 2026-12-07T02:20:36Z | 2026-12-07T02:20:36Z | 0.109 | 1 |
| 021b04795a | 2026-12-07T02:20:40Z | S_without_8 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 3.706 | SAT |  | 2026-12-07T02:20:36Z | 2026-12-07T02:20:40Z | 3.281 | 1 |
| 944f612f97 | 2026-12-07T02:20:51Z | S_without_8 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 10.711 | SAT |  | 2026-12-07T02:20:40Z | 2026-12-07T02:20:51Z | 9.359 | 1 |
| e85a92ef81 | 2026-12-07T02:20:52Z | S_without_8 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 1.242 | SAT |  | 2026-12-07T02:20:51Z | 2026-12-07T02:20:52Z | 0.219 | 1 |
| ff4e9ebe84 | 2026-12-07T02:20:48Z | S_without_8 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 1.145 | UNSAT |  | 2026-12-07T02:20:47Z | 2026-12-07T02:20:48Z | 0.984 | 1 |
| 10783fc076 | 2026-12-07T02:20:49Z | S_without_8 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 1.063 | SAT |  | 2026-12-07T02:20:48Z | 2026-12-07T02:20:49Z | 0.719 | 1 |
| a6fad50889 | 2026-12-07T02:20:49Z | S_without_8 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 0.466 | SAT |  | 2026-12-07T02:20:49Z | 2026-12-07T02:20:49Z | 0.141 | 1 |
| 119d50a026 | 2026-12-07T02:20:53Z | S_without_8 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 3.213 | SAT |  | 2026-12-07T02:20:49Z | 2026-12-07T02:20:53Z | 2.844 | 1 |
| 851e891234 | 2026-12-07T02:20:54Z | S_without_8 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 1.272 | SAT |  | 2026-12-07T02:20:53Z | 2026-12-07T02:20:54Z | 0.828 | 1 |
| 8c75688d98 | 2026-12-07T02:20:54Z | S_without_8 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 0.395 | SAT |  | 2026-12-07T02:20:54Z | 2026-12-07T02:20:54Z | 0.094 | 1 |
| a3d7b39d0a | 2026-12-07T02:20:56Z | S_without_8 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 4.069 | SAT |  | 2026-12-07T02:20:52Z | 2026-12-07T02:20:56Z | 2.750 | 1 |
| c37de0d5d0 | 2026-12-07T02:20:57Z | S_without_8 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.313 | SAT |  | 2026-12-07T02:20:56Z | 2026-12-07T02:20:57Z | 0.234 | 1 |
| 263f9c5ce7 | 2026-12-07T02:20:59Z | S_without_8 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.398 | SAT |  | 2026-12-07T02:20:57Z | 2026-12-07T02:20:59Z | 0.281 | 1 |
| 31ee5f7908 | 2026-12-07T02:21:03Z | S_without_8 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 4.615 | SAT |  | 2026-12-07T02:20:59Z | 2026-12-07T02:21:03Z | 3.531 | 1 |
| 7bbcb284bd | 2026-12-07T02:21:16Z | S_without_8 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 22.172 | SAT |  | 2026-12-07T02:20:54Z | 2026-12-07T02:21:16Z | 19.000 | 1 |
| c870b05ee5 | 2026-12-07T02:21:20Z | S_without_8 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 3.450 | SAT |  | 2026-12-07T02:21:16Z | 2026-12-07T02:21:20Z | 0.734 | 1 |
| 47f4e824a9 | 2026-12-07T02:22:04Z | S_without_8 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 43.789 | SAT |  | 2026-12-07T02:21:20Z | 2026-12-07T02:22:04Z | 40.609 | 1 |
| 02d84735b0 | 2026-12-07T02:22:43Z | S_without_8 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 39.317 | SAT |  | 2026-12-07T02:22:04Z | 2026-12-07T02:22:43Z | 36.312 | 1 |
| 24dbd4d2ce | 2026-12-07T02:23:18Z | S_without_8 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 34.792 | SAT |  | 2026-12-07T02:22:43Z | 2026-12-07T02:23:18Z | 31.969 | 1 |
| 0ba68672f1 | 2026-12-07T02:23:21Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 2.808 | SAT |  | 2026-12-07T02:23:18Z | 2026-12-07T02:23:21Z | 2.609 | 1 |
| 948ee8203d | 2026-12-07T02:23:23Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.984 | SAT |  | 2026-12-07T02:23:21Z | 2026-12-07T02:23:23Z | 1.750 | 1 |
| b6f01e81fa | 2026-12-07T02:23:24Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.747 | SAT |  | 2026-12-07T02:23:23Z | 2026-12-07T02:23:24Z | 1.578 | 1 |
| 8e0d209d58 | 2026-12-07T02:23:25Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.237 | SAT |  | 2026-12-07T02:23:24Z | 2026-12-07T02:23:25Z | 0.047 | 1 |
| 67d9d484b4 | 2026-12-07T02:25:16Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 3.674 | SAT |  | 2026-12-07T02:25:13Z | 2026-12-07T02:25:16Z | 3.297 | 1 |
| 96f5aec6b9 | 2026-12-07T02:25:17Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.455 | SAT |  | 2026-12-07T02:25:16Z | 2026-12-07T02:25:17Z | 0.109 | 1 |
| 6b7e42f954 | 2026-12-07T02:25:17Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.394 | SAT |  | 2026-12-07T02:25:17Z | 2026-12-07T02:25:17Z | 0.094 | 1 |
| 3402810ee7 | 2026-12-07T02:26:47Z | S_without_8 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 90.039 | SAT |  | 2026-12-07T02:25:17Z | 2026-12-07T02:26:47Z | 88.750 | 1 |
| 683dd6115e | 2026-12-07T02:23:29Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 4.502 | SAT |  | 2026-12-07T02:23:25Z | 2026-12-07T02:23:29Z | 3.938 | 1 |
| cc82919338 | 2026-12-07T02:23:30Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 0.687 | SAT |  | 2026-12-07T02:23:29Z | 2026-12-07T02:23:30Z | 0.188 | 1 |
| 599659d5d6 | 2026-12-07T02:23:33Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 3.054 | SAT |  | 2026-12-07T02:23:30Z | 2026-12-07T02:23:33Z | 2.484 | 1 |
| a30928407e | 2026-12-07T02:23:33Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 0.563 | SAT |  | 2026-12-07T02:23:33Z | 2026-12-07T02:23:33Z | 0.109 | 1 |
| f8eb658156 | 2026-12-07T02:28:02Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 149.591 | SAT |  | 2026-12-07T02:25:32Z | 2026-12-07T02:28:02Z | 147.266 | 1 |
| 451d828c51 | 2026-12-07T02:28:03Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 1.038 | SAT |  | 2026-12-07T02:28:02Z | 2026-12-07T02:28:03Z | 0.281 | 1 |
| 015ff10bf2 | 2026-12-07T02:28:17Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 14.275 | SAT |  | 2026-12-07T02:28:03Z | 2026-12-07T02:28:17Z | 13.359 | 1 |
| bf6597f4d6 | 2026-12-07T02:28:18Z | S_without_8 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 0.906 | SAT |  | 2026-12-07T02:28:17Z | 2026-12-07T02:28:18Z | 0.172 | 1 |
| d998d6849e | 2026-12-07T02:26:04Z | S_without_8 | dp_weak_lmark:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.257 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:21:03Z | 2026-12-07T02:26:04Z | 296.781 | 1 |
| 1ccdf6ab4b | 2026-12-07T02:28:34Z | S_without_8 | dp_weak_lmark:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.438 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:23:34Z | 2026-12-07T02:28:34Z | 296.578 | 1 |
| fa661e0445 | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.017 | UNSAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.016 | 1 |
| 32c1c30ee1 | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.020 | SAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.000 | 1 |
| bf31fb0ee0 | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.020 | SAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.000 | 1 |
| 7f70549851 | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.016 | SAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.000 | 1 |
| 52239536f5 | 2026-12-07T02:20:01Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.050 | UNSAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:01Z | 0.031 | 1 |
| 576838b071 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.038 | SAT |  | 2026-12-07T02:20:01Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| cc09a92db5 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.044 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| cba48432a9 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.035 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| 936b1ed808 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.127 | UNSAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.078 | 1 |
| ec551c8246 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.096 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| 3f70ffda66 | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.054 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| e4da66ea6b | 2026-12-07T02:20:02Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.048 | SAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:02Z | 0.016 | 1 |
| fe3a7193e8 | 2026-12-07T02:20:03Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.326 | UNSAT |  | 2026-12-07T02:20:02Z | 2026-12-07T02:20:03Z | 0.281 | 1 |
| c926fadb86 | 2026-12-07T02:20:03Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.065 | SAT |  | 2026-12-07T02:20:03Z | 2026-12-07T02:20:03Z | 0.016 | 1 |
| a5188106b3 | 2026-12-07T02:20:03Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.076 | SAT |  | 2026-12-07T02:20:03Z | 2026-12-07T02:20:03Z | 0.016 | 1 |
| 1503524f12 | 2026-12-07T02:20:04Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.060 | SAT |  | 2026-12-07T02:20:03Z | 2026-12-07T02:20:04Z | 0.016 | 1 |
| 5885fbc2de | 2026-12-07T02:20:04Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.662 | UNSAT |  | 2026-12-07T02:20:04Z | 2026-12-07T02:20:04Z | 0.594 | 1 |
| a5cde1d060 | 2026-12-07T02:20:05Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.114 | SAT |  | 2026-12-07T02:20:05Z | 2026-12-07T02:20:05Z | 0.016 | 1 |
| 31c2a2066c | 2026-12-07T02:20:05Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.100 | SAT |  | 2026-12-07T02:20:05Z | 2026-12-07T02:20:05Z | 0.031 | 1 |
| 5633f09980 | 2026-12-07T02:20:06Z | S_without_8 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.131 | SAT |  | 2026-12-07T02:20:05Z | 2026-12-07T02:20:06Z | 0.047 | 1 |
| 7d53e012b7 | 2026-12-07T02:20:30Z | S_without_8 | dp_weak_lmark:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 23.948 | UNSAT |  | 2026-12-07T02:20:06Z | 2026-12-07T02:20:30Z | 23.484 | 1 |
| e69fd7ddf0 | 2026-12-07T02:25:13Z | S_without_8 | dp_weak_lmark:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.683 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:20:12Z | 2026-12-07T02:25:13Z | 296.531 | 1 |
| 5a0a88bcff | 2026-12-07T02:25:32Z | S_without_8 | dp_weak_lmark:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 302.505 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:20:30Z | 2026-12-07T02:25:32Z | 297.688 | 1 |
| 60f8864c65 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.014 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.016 | 1 |
| 68d769edb7 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.014 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.000 | 1 |
| fe75f4e23d | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.032 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.031 | 1 |
| 836d300677 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.035 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.016 | 1 |
| cafda31cdb | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.070 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.047 | 1 |
| dea88928d9 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.062 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.031 | 1 |
| 38fdc196d4 | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.111 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:41Z | 0.094 | 1 |
| 690ca39be5 | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.145 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:41Z | 0.125 | 1 |
| 02ae8c8707 | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.272 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:41Z | 0.234 | 1 |
| 1903e99ddf | 2026-12-07T02:09:42Z | S_without_8 | rel_no_b:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.305 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:42Z | 0.281 | 1 |
| 9d56000580 | 2026-12-07T02:09:46Z | S_without_8 | rel_no_b:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 1.017 | SAT |  | 2026-12-07T02:09:45Z | 2026-12-07T02:09:46Z | 0.922 | 1 |
| 9797bebd2a | 2026-12-07T02:09:57Z | S_without_8 | rel_no_b:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 11.780 | UNSAT |  | 2026-12-07T02:09:46Z | 2026-12-07T02:09:57Z | 11.594 | 1 |
| e7ff39e792 | 2026-12-07T02:10:04Z | S_without_8 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.802 | SAT |  | 2026-12-07T02:10:02Z | 2026-12-07T02:10:04Z | 1.609 | 1 |
| e669bb3902 | 2026-12-07T02:14:22Z | S_without_8 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 258.293 | SAT |  | 2026-12-07T02:10:04Z | 2026-12-07T02:14:22Z | 254.859 | 1 |
| 595070d810 | 2026-12-07T02:14:24Z | S_without_8 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.338 | SAT |  | 2026-12-07T02:14:22Z | 2026-12-07T02:14:24Z | 1.188 | 1 |
| eace508aa4 | 2026-12-07T02:14:28Z | S_without_8 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 4.298 | UNSAT |  | 2026-12-07T02:14:24Z | 2026-12-07T02:14:28Z | 4.125 | 1 |
| f8eeeff67a | 2026-12-07T02:14:54Z | S_without_8 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 25.527 | SAT |  | 2026-12-07T02:14:28Z | 2026-12-07T02:14:54Z | 24.812 | 1 |
| 13974534a7 | 2026-12-07T02:15:00Z | S_without_8 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 6.534 | SAT |  | 2026-12-07T02:14:54Z | 2026-12-07T02:15:00Z | 5.984 | 1 |
| 8313c4a634 | 2026-12-07T02:15:06Z | S_without_8 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 5.393 | SAT |  | 2026-12-07T02:15:00Z | 2026-12-07T02:15:06Z | 4.969 | 1 |
| 36d6b45c07 | 2026-12-07T02:15:45Z | S_without_8 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 39.593 | UNSAT |  | 2026-12-07T02:15:06Z | 2026-12-07T02:15:45Z | 38.859 | 1 |
| 927ed01482 | 2026-12-07T02:14:36Z | S_without_8 | rel_no_b:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.139 | UNSAT |  | 2026-12-07T02:14:36Z | 2026-12-07T02:14:36Z | 0.094 | 1 |
| 03d9828b53 | 2026-12-07T02:14:40Z | S_without_8 | rel_no_b:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 3.946 | SAT |  | 2026-12-07T02:14:36Z | 2026-12-07T02:14:40Z | 3.781 | 1 |
| bd640cd1a2 | 2026-12-07T02:15:08Z | S_without_8 | rel_no_b:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 27.913 | UNSAT |  | 2026-12-07T02:14:40Z | 2026-12-07T02:15:08Z | 27.438 | 1 |
| 33764a541b | 2026-12-07T02:15:04Z | S_without_8 | rel_no_b:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 6.158 | SAT |  | 2026-12-07T02:14:58Z | 2026-12-07T02:15:04Z | 5.609 | 1 |
| 57e99e207f | 2026-12-07T02:19:59Z | S_without_8 | rel_no_b:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 294.427 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:15:04Z | 2026-12-07T02:19:59Z | 289.984 | 1 |
| 3e0c01ffb4 | 2026-12-07T02:17:03Z | S_without_8 | rel_no_b:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 115.399 | SAT |  | 2026-12-07T02:15:08Z | 2026-12-07T02:17:03Z | 112.594 | 1 |
| c3c3b70558 | 2026-12-07T02:20:09Z | S_without_8 | rel_no_b:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 186.154 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:17:03Z | 2026-12-07T02:20:09Z | 182.922 | 1 |
| 929a7376ba | 2026-12-07T02:15:46Z | S_without_8 | rel_no_b:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.255 | UNSAT |  | 2026-12-07T02:15:45Z | 2026-12-07T02:15:46Z | 0.156 | 1 |
| 6ca0af3c43 | 2026-12-07T02:19:59Z | S_without_8 | rel_no_b:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.851 | UNSAT |  | 2026-12-07T02:19:59Z | 2026-12-07T02:19:59Z | 0.688 | 1 |
| 497cc364ec | 2026-12-07T02:15:46Z | S_without_8 | rel_no_b:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 0.725 | UNSAT |  | 2026-12-07T02:15:46Z | 2026-12-07T02:15:46Z | 0.516 | 1 |
| 69194d683f | 2026-12-07T02:20:01Z | S_without_8 | rel_no_b:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 1.716 | UNSAT |  | 2026-12-07T02:19:59Z | 2026-12-07T02:20:01Z | 1.281 | 1 |
| 7f5ad8174c | 2026-12-07T02:20:27Z | S_without_8 | rel_no_b:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.189 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:15:27Z | 2026-12-07T02:20:27Z | 296.094 | 1 |
| f9783993fb | 2026-12-07T02:20:47Z | S_without_8 | rel_no_b:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.302 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:15:46Z | 2026-12-07T02:20:47Z | 296.234 | 1 |
| 809cb6e730 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.018 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.016 | 1 |
| 03ccc27010 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.014 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.000 | 1 |
| a59dcdb557 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.032 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.016 | 1 |
| 644b9e36f3 | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.033 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.016 | 1 |
| 6697e4145c | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.067 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.031 | 1 |
| d53e9ea66c | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.056 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.031 | 1 |
| a3eace869d | 2026-12-07T02:09:40Z | S_without_8 | rel_no_b:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.102 | UNSAT |  | 2026-12-07T02:09:40Z | 2026-12-07T02:09:40Z | 0.062 | 1 |
| 2d1c9fc85e | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.137 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:41Z | 0.078 | 1 |
| a8bb8745b1 | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.162 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:41Z | 0.125 | 1 |
| 3ccbf3b3e0 | 2026-12-07T02:09:41Z | S_without_8 | rel_no_b:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.148 | UNSAT |  | 2026-12-07T02:09:41Z | 2026-12-07T02:09:41Z | 0.109 | 1 |
| 079d734abf | 2026-12-07T02:09:45Z | S_without_8 | rel_no_b:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 2.799 | UNSAT |  | 2026-12-07T02:09:42Z | 2026-12-07T02:09:45Z | 2.688 | 1 |
| fb80e5fa30 | 2026-12-07T02:14:58Z | S_without_8 | rel_no_b:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.473 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:09:57Z | 2026-12-07T02:14:58Z | 297.016 | 1 |
| ef6a22a388 | 2026-12-07T02:15:27Z | S_without_8 | rel_no_b:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.979 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T02:10:26Z | 2026-12-07T02:15:27Z | 297.109 | 1 |
| 47724049f3 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.029 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 9312966283 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.032 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 1d42bd85bf | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.031 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.000 | 1 |
| cc0b378a44 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.029 | UNSAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.000 | 1 |
| 30fbc3399c | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.029 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 399cc88602 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.026 | UNSAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 62fa575589 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.060 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.016 | 1 |
| 2156a40352 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.068 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.031 | 1 |
| 615e08f844 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.148 | UNSAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.109 | 1 |
| 7cb810666b | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.068 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.016 | 1 |
| 2e4556830a | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.056 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.031 | 1 |
| 1aa0b980ec | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.060 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.031 | 1 |
| 5680b781fa | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.050 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.016 | 1 |
| dd68c6f9fd | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.099 | SAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.031 | 1 |
| d4170dae9a | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.096 | SAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.016 | 1 |
| 4e12b9ebd1 | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.303 | UNSAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.250 | 1 |
| ae8dde538c | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.085 | SAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:13Z | 0.031 | 1 |
| cc9ed97e4b | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.069 | SAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:13Z | 0.031 | 1 |
| d500cdf742 | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.147 | SAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:13Z | 0.047 | 1 |
| 96e09cb956 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.130 | SAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:14Z | 0.047 | 1 |
| 950951fad6 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.168 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.094 | 1 |
| 89f24a1740 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.214 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.156 | 1 |
| c278c828d3 | 2026-12-07T01:33:15Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.111 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:15Z | 0.031 | 1 |
| 95dd3b00bc | 2026-12-07T01:33:15Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.174 | SAT |  | 2026-12-07T01:33:15Z | 2026-12-07T01:33:15Z | 0.078 | 1 |
| 84dcc8cc5f | 2026-12-07T01:33:15Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.220 | SAT |  | 2026-12-07T01:33:15Z | 2026-12-07T01:33:15Z | 0.078 | 1 |
| 01d7f9fe88 | 2026-12-07T01:33:15Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.149 | SAT |  | 2026-12-07T01:33:15Z | 2026-12-07T01:33:15Z | 0.047 | 1 |
| 675388cf1d | 2026-12-07T01:33:17Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.206 | SAT |  | 2026-12-07T01:33:16Z | 2026-12-07T01:33:17Z | 0.047 | 1 |
| d730432479 | 2026-12-07T01:33:17Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.256 | SAT |  | 2026-12-07T01:33:17Z | 2026-12-07T01:33:17Z | 0.094 | 1 |
| b6246575d2 | 2026-12-07T01:33:18Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.530 | SAT |  | 2026-12-07T01:33:17Z | 2026-12-07T01:33:18Z | 0.359 | 1 |
| 25e4f1ea8c | 2026-12-07T01:33:18Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.607 | SAT |  | 2026-12-07T01:33:18Z | 2026-12-07T01:33:18Z | 0.469 | 1 |
| a17a8d1605 | 2026-12-07T01:33:18Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.167 | SAT |  | 2026-12-07T01:33:18Z | 2026-12-07T01:33:18Z | 0.047 | 1 |
| 5fe0fd59db | 2026-12-07T01:33:19Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.274 | SAT |  | 2026-12-07T01:33:18Z | 2026-12-07T01:33:19Z | 0.141 | 1 |
| ab82495b69 | 2026-12-07T01:33:20Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.196 | SAT |  | 2026-12-07T01:33:20Z | 2026-12-07T01:33:20Z | 0.047 | 1 |
| 85ca6d0b85 | 2026-12-07T01:33:20Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.134 | SAT |  | 2026-12-07T01:33:20Z | 2026-12-07T01:33:20Z | 0.047 | 1 |
| e19ab51a66 | 2026-12-07T01:33:20Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.141 | SAT |  | 2026-12-07T01:33:20Z | 2026-12-07T01:33:20Z | 0.047 | 1 |
| 92b821faa0 | 2026-12-07T01:33:48Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 0.317 | SAT |  | 2026-12-07T01:33:47Z | 2026-12-07T01:33:48Z | 0.094 | 1 |
| a4d0b79655 | 2026-12-07T01:33:48Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 0.405 | SAT |  | 2026-12-07T01:33:48Z | 2026-12-07T01:33:48Z | 0.188 | 1 |
| bab3990275 | 2026-12-07T01:33:49Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 0.820 | SAT |  | 2026-12-07T01:33:48Z | 2026-12-07T01:33:49Z | 0.609 | 1 |
| 30c75cfca4 | 2026-12-07T01:33:52Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 2.655 | SAT |  | 2026-12-07T01:33:49Z | 2026-12-07T01:33:52Z | 2.359 | 1 |
| e02979b516 | 2026-12-07T01:35:51Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.234 | SAT |  | 2026-12-07T01:35:50Z | 2026-12-07T01:35:51Z | 0.312 | 1 |
| c0f711097d | 2026-12-07T01:35:53Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.610 | SAT |  | 2026-12-07T01:35:51Z | 2026-12-07T01:35:53Z | 0.641 | 1 |
| 0d2105a2ff | 2026-12-07T01:35:54Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.351 | SAT |  | 2026-12-07T01:35:53Z | 2026-12-07T01:35:54Z | 0.484 | 1 |
| 6863100a74 | 2026-12-07T01:36:25Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 30.690 | SAT |  | 2026-12-07T01:35:54Z | 2026-12-07T01:36:25Z | 29.641 | 1 |
| b0963f9807 | 2026-12-07T01:36:26Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.946 | SAT |  | 2026-12-07T01:36:25Z | 2026-12-07T01:36:26Z | 0.250 | 1 |
| 731836f40a | 2026-12-07T01:36:27Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 1.464 | SAT |  | 2026-12-07T01:36:26Z | 2026-12-07T01:36:27Z | 0.719 | 1 |
| 2da2d3f41b | 2026-12-07T01:36:33Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 6.183 | SAT |  | 2026-12-07T01:36:27Z | 2026-12-07T01:36:33Z | 5.594 | 1 |
| 2f95ee5681 | 2026-12-07T01:36:36Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 3.023 | SAT |  | 2026-12-07T01:36:33Z | 2026-12-07T01:36:36Z | 0.594 | 1 |
| c870006266 | 2026-12-07T01:36:40Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 3.790 | SAT |  | 2026-12-07T01:36:36Z | 2026-12-07T01:36:40Z | 1.375 | 1 |
| 4b882962a9 | 2026-12-07T01:36:45Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 4.388 | SAT |  | 2026-12-07T01:36:40Z | 2026-12-07T01:36:45Z | 2.266 | 1 |
| d436fbd9bd | 2026-12-07T01:36:48Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 3.746 | SAT |  | 2026-12-07T01:36:45Z | 2026-12-07T01:36:48Z | 1.672 | 1 |
| 86dd2990d3 | 2026-12-07T01:41:12Z | TOdd8_no1_7 | dp_weak_lmark:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 263.794 | SAT |  | 2026-12-07T01:36:48Z | 2026-12-07T01:41:12Z | 257.953 | 1 |
| b0f19749de | 2026-12-07T01:36:58Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.380 | SAT |  | 2026-12-07T01:36:57Z | 2026-12-07T01:36:58Z | 0.109 | 1 |
| b30330f98f | 2026-12-07T01:36:58Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.346 | SAT |  | 2026-12-07T01:36:58Z | 2026-12-07T01:36:58Z | 0.078 | 1 |
| d4d4a8f8ad | 2026-12-07T01:36:59Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.562 | SAT |  | 2026-12-07T01:36:58Z | 2026-12-07T01:36:59Z | 0.328 | 1 |
| dcd531e927 | 2026-12-07T01:37:02Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 3.460 | UNSAT |  | 2026-12-07T01:36:59Z | 2026-12-07T01:37:02Z | 3.234 | 1 |
| 33226c83b0 | 2026-12-07T01:37:04Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 1.258 | SAT |  | 2026-12-07T01:37:02Z | 2026-12-07T01:37:04Z | 0.297 | 1 |
| 9f34ef98c4 | 2026-12-07T01:37:06Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 2.354 | SAT |  | 2026-12-07T01:37:04Z | 2026-12-07T01:37:06Z | 1.391 | 1 |
| 780420bee8 | 2026-12-07T01:37:09Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 2.700 | SAT |  | 2026-12-07T01:37:06Z | 2026-12-07T01:37:09Z | 1.938 | 1 |
| 621fae959e | 2026-12-07T01:38:44Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 94.842 | SAT |  | 2026-12-07T01:37:09Z | 2026-12-07T01:38:44Z | 92.797 | 1 |
| f529bfad33 | 2026-12-07T01:38:47Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 3.895 | SAT |  | 2026-12-07T01:38:44Z | 2026-12-07T01:38:47Z | 0.812 | 1 |
| 220b737f74 | 2026-12-07T01:38:55Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 7.667 | SAT |  | 2026-12-07T01:38:47Z | 2026-12-07T01:38:55Z | 4.703 | 1 |
| 43368e9ca2 | 2026-12-07T01:39:00Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 4.784 | SAT |  | 2026-12-07T01:38:55Z | 2026-12-07T01:39:00Z | 2.250 | 1 |
| 08d5a337ec | 2026-12-07T01:39:08Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 7.645 | SAT |  | 2026-12-07T01:39:00Z | 2026-12-07T01:39:08Z | 4.844 | 1 |
| 5b2badc1c3 | 2026-12-07T01:39:16Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 8.172 | SAT |  | 2026-12-07T01:39:08Z | 2026-12-07T01:39:16Z | 5.656 | 1 |
| 27d536806b | 2026-12-07T01:39:49Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 32.757 | SAT |  | 2026-12-07T01:39:16Z | 2026-12-07T01:39:49Z | 30.031 | 1 |
| e26add5481 | 2026-12-07T01:39:51Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 2.015 | SAT |  | 2026-12-07T01:39:49Z | 2026-12-07T01:39:51Z | 0.422 | 1 |
| 05eba683f9 | 2026-12-07T01:39:54Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 3.470 | SAT |  | 2026-12-07T01:39:51Z | 2026-12-07T01:39:54Z | 1.812 | 1 |
| 87d5c7cbe1 | 2026-12-07T01:39:09Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 15.707 | SAT |  | 2026-12-07T01:38:53Z | 2026-12-07T01:39:09Z | 7.297 | 1 |
| 6ca674fc78 | 2026-12-07T01:39:19Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 10.495 | SAT |  | 2026-12-07T01:39:09Z | 2026-12-07T01:39:19Z | 3.891 | 1 |
| d54605aafb | 2026-12-07T01:39:31Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 12.335 | SAT |  | 2026-12-07T01:39:19Z | 2026-12-07T01:39:31Z | 5.547 | 1 |
| 7c3e151b8a | 2026-12-07T01:39:50Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 18.981 | SAT |  | 2026-12-07T01:39:31Z | 2026-12-07T01:39:50Z | 12.469 | 1 |
| 3fedd0f207 | 2026-12-07T01:39:57Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 6.206 | SAT |  | 2026-12-07T01:39:50Z | 2026-12-07T01:39:57Z | 2.094 | 1 |
| ecebc0c01f | 2026-12-07T01:40:43Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 46.083 | SAT |  | 2026-12-07T01:39:57Z | 2026-12-07T01:40:43Z | 40.672 | 1 |
| 9c626475a5 | 2026-12-07T01:41:00Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 17.384 | SAT |  | 2026-12-07T01:40:43Z | 2026-12-07T01:41:00Z | 12.812 | 1 |
| f836f7cd16 | 2026-12-07T01:43:59Z | TOdd8_no1_7 | dp_weak_lmark:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 179.032 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:41:00Z | 2026-12-07T01:43:59Z | 172.906 | 1 |
| 32d752fa9f | 2026-12-07T01:40:59Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.427 | SAT |  | 2026-12-07T01:40:59Z | 2026-12-07T01:40:59Z | 0.109 | 1 |
| 3845c4090e | 2026-12-07T01:41:00Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.668 | SAT |  | 2026-12-07T01:40:59Z | 2026-12-07T01:41:00Z | 0.281 | 1 |
| 5b06ad0029 | 2026-12-07T01:41:00Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.428 | SAT |  | 2026-12-07T01:41:00Z | 2026-12-07T01:41:00Z | 0.141 | 1 |
| 2333f2085f | 2026-12-07T01:41:01Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.961 | SAT |  | 2026-12-07T01:41:00Z | 2026-12-07T01:41:01Z | 0.641 | 1 |
| 7e544a5a97 | 2026-12-07T01:41:01Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.376 | SAT |  | 2026-12-07T01:41:01Z | 2026-12-07T01:41:01Z | 0.109 | 1 |
| 2676d55a8d | 2026-12-07T01:41:02Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.402 | SAT |  | 2026-12-07T01:41:01Z | 2026-12-07T01:41:02Z | 0.156 | 1 |
| ef1947ddc2 | 2026-12-07T01:41:35Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 1.047 | SAT |  | 2026-12-07T01:41:34Z | 2026-12-07T01:41:35Z | 0.281 | 1 |
| 5331721bb9 | 2026-12-07T01:41:36Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.885 | SAT |  | 2026-12-07T01:41:35Z | 2026-12-07T01:41:36Z | 0.203 | 1 |
| 2e2097e3ce | 2026-12-07T01:41:38Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 2.055 | SAT |  | 2026-12-07T01:41:36Z | 2026-12-07T01:41:38Z | 1.375 | 1 |
| 26200b04b3 | 2026-12-07T01:41:39Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.898 | SAT |  | 2026-12-07T01:41:38Z | 2026-12-07T01:41:39Z | 0.328 | 1 |
| 0c85f9fe46 | 2026-12-07T01:41:40Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 0.975 | SAT |  | 2026-12-07T01:41:39Z | 2026-12-07T01:41:40Z | 0.500 | 1 |
| b4b154e8d0 | 2026-12-07T01:41:04Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.853 | SAT |  | 2026-12-07T01:41:02Z | 2026-12-07T01:41:04Z | 0.547 | 1 |
| e7cea8b385 | 2026-12-07T01:41:06Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 2.214 | SAT |  | 2026-12-07T01:41:04Z | 2026-12-07T01:41:06Z | 0.984 | 1 |
| 6f224346b4 | 2026-12-07T01:41:09Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 3.171 | SAT |  | 2026-12-07T01:41:06Z | 2026-12-07T01:41:09Z | 2.000 | 1 |
| bc2f9f06cf | 2026-12-07T01:41:11Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.438 | SAT |  | 2026-12-07T01:41:09Z | 2026-12-07T01:41:11Z | 0.359 | 1 |
| 9b497e6f65 | 2026-12-07T01:41:12Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 1.785 | SAT |  | 2026-12-07T01:41:11Z | 2026-12-07T01:41:12Z | 0.734 | 1 |
| a311c61ca1 | 2026-12-07T01:41:21Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 8.537 | SAT |  | 2026-12-07T01:41:12Z | 2026-12-07T01:41:21Z | 7.500 | 1 |
| af53008bca | 2026-12-07T01:41:28Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 6.774 | SAT |  | 2026-12-07T01:41:21Z | 2026-12-07T01:41:28Z | 5.812 | 1 |
| 5fa6c61d8d | 2026-12-07T01:41:34Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 6.573 | SAT |  | 2026-12-07T01:41:28Z | 2026-12-07T01:41:34Z | 5.547 | 1 |
| cfac107184 | 2026-12-07T01:41:44Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 3.799 | SAT |  | 2026-12-07T01:41:40Z | 2026-12-07T01:41:44Z | 1.422 | 1 |
| 5683e67c94 | 2026-12-07T01:41:47Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 3.240 | SAT |  | 2026-12-07T01:41:44Z | 2026-12-07T01:41:47Z | 1.500 | 1 |
| bae5872af6 | 2026-12-07T01:41:50Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 2.713 | SAT |  | 2026-12-07T01:41:47Z | 2026-12-07T01:41:50Z | 1.125 | 1 |
| 208c1a5115 | 2026-12-07T01:42:02Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 11.484 | SAT |  | 2026-12-07T01:41:50Z | 2026-12-07T01:42:02Z | 10.016 | 1 |
| 29b3631c80 | 2026-12-07T01:42:03Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 1.750 | SAT |  | 2026-12-07T01:42:02Z | 2026-12-07T01:42:03Z | 0.312 | 1 |
| 1b36883670 | 2026-12-07T01:42:08Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 4.130 | SAT |  | 2026-12-07T01:42:03Z | 2026-12-07T01:42:08Z | 2.906 | 1 |
| 3863bb9961 | 2026-12-07T01:42:14Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 6.013 | SAT |  | 2026-12-07T01:42:08Z | 2026-12-07T01:42:14Z | 4.672 | 1 |
| 6974d88853 | 2026-12-07T01:39:55Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 0.467 | SAT |  | 2026-12-07T01:39:54Z | 2026-12-07T01:39:55Z | 0.141 | 1 |
| 2a8a17d809 | 2026-12-07T01:39:57Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 2.176 | SAT |  | 2026-12-07T01:39:55Z | 2026-12-07T01:39:57Z | 1.875 | 1 |
| b34253dc2b | 2026-12-07T01:44:55Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 297.902 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:39:57Z | 2026-12-07T01:44:55Z | 293.828 | 1 |
| 7944d18c65 | 2026-12-07T01:41:14Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 1.563 | SAT |  | 2026-12-07T01:41:12Z | 2026-12-07T01:41:14Z | 0.906 | 1 |
| 27248d4732 | 2026-12-07T01:41:18Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 3.998 | SAT |  | 2026-12-07T01:41:14Z | 2026-12-07T01:41:18Z | 3.359 | 1 |
| 83599146a2 | 2026-12-07T01:46:14Z | TOdd8_no1_7 | dp_weak_lmark:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 296.050 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:41:18Z | 2026-12-07T01:46:14Z | 290.750 | 1 |
| 398287d500 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.030 | UNSAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 9bfe73becd | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.027 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.000 | 1 |
| bedc30320d | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.026 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| ae0d508353 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.025 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 4e7d6a8724 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.025 | UNSAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.016 | 1 |
| 29242104f0 | 2026-12-07T01:33:10Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.076 | SAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:10Z | 0.031 | 1 |
| 42f32f476f | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.076 | UNSAT |  | 2026-12-07T01:33:10Z | 2026-12-07T01:33:11Z | 0.062 | 1 |
| 7963c6bd41 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.052 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.000 | 1 |
| 5ccb5b72a7 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.049 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.031 | 1 |
| ed039a4446 | 2026-12-07T01:33:11Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.053 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:11Z | 0.016 | 1 |
| 07c00e7611 | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.145 | SAT |  | 2026-12-07T01:33:11Z | 2026-12-07T01:33:12Z | 0.078 | 1 |
| b2ae0a9383 | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.177 | UNSAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.141 | 1 |
| 01c79e2f28 | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.073 | SAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.016 | 1 |
| f8b526234d | 2026-12-07T01:33:12Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.074 | SAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:12Z | 0.016 | 1 |
| febad98c08 | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.066 | SAT |  | 2026-12-07T01:33:12Z | 2026-12-07T01:33:13Z | 0.031 | 1 |
| 8400f26fa7 | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.142 | SAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:13Z | 0.062 | 1 |
| 0949bf85a0 | 2026-12-07T01:33:13Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.319 | UNSAT |  | 2026-12-07T01:33:13Z | 2026-12-07T01:33:13Z | 0.250 | 1 |
| ac305a80ca | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.105 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.047 | 1 |
| 9f7d6a8fb7 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.101 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.031 | 1 |
| 14a8415b33 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.089 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.031 | 1 |
| 7b4d26d3f0 | 2026-12-07T01:33:14Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.184 | SAT |  | 2026-12-07T01:33:14Z | 2026-12-07T01:33:14Z | 0.109 | 1 |
| 25318b1945 | 2026-12-07T01:33:16Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.392 | SAT |  | 2026-12-07T01:33:15Z | 2026-12-07T01:33:16Z | 0.203 | 1 |
| 229cc0b105 | 2026-12-07T01:33:16Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.793 | UNSAT |  | 2026-12-07T01:33:16Z | 2026-12-07T01:33:16Z | 0.641 | 1 |
| 15ce23621f | 2026-12-07T01:33:19Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.194 | SAT |  | 2026-12-07T01:33:19Z | 2026-12-07T01:33:19Z | 0.078 | 1 |
| 6853224e4a | 2026-12-07T01:33:19Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.147 | SAT |  | 2026-12-07T01:33:19Z | 2026-12-07T01:33:19Z | 0.047 | 1 |
| 95b4c4477b | 2026-12-07T01:33:19Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.154 | SAT |  | 2026-12-07T01:33:19Z | 2026-12-07T01:33:19Z | 0.047 | 1 |
| 09d24b0da4 | 2026-12-07T01:33:19Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.152 | SAT |  | 2026-12-07T01:33:19Z | 2026-12-07T01:33:19Z | 0.047 | 1 |
| c6ae4bc1cc | 2026-12-07T01:33:20Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.130 | SAT |  | 2026-12-07T01:33:19Z | 2026-12-07T01:33:20Z | 0.031 | 1 |
| 99dbc99c2a | 2026-12-07T01:33:20Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.150 | SAT |  | 2026-12-07T01:33:20Z | 2026-12-07T01:33:20Z | 0.047 | 1 |
| 21eb4446d5 | 2026-12-07T01:33:21Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 0.542 | SAT |  | 2026-12-07T01:33:20Z | 2026-12-07T01:33:21Z | 0.344 | 1 |
| ce3b13179a | 2026-12-07T01:33:21Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 0.655 | SAT |  | 2026-12-07T01:33:21Z | 2026-12-07T01:33:21Z | 0.422 | 1 |
| f7159eae47 | 2026-12-07T01:33:47Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 25.903 | UNSAT |  | 2026-12-07T01:33:21Z | 2026-12-07T01:33:47Z | 25.453 | 1 |
| 1a884462cc | 2026-12-07T01:33:59Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 7.161 | SAT |  | 2026-12-07T01:33:52Z | 2026-12-07T01:33:59Z | 6.281 | 1 |
| 19ed08aa7d | 2026-12-07T01:34:07Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 7.704 | SAT |  | 2026-12-07T01:33:59Z | 2026-12-07T01:34:07Z | 6.922 | 1 |
| 348d3b4f59 | 2026-12-07T01:38:53Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 286.159 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:34:07Z | 2026-12-07T01:38:53Z | 281.953 | 1 |
| 4caf1029c6 | 2026-12-07T01:36:04Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 8.284 | SAT |  | 2026-12-07T01:35:55Z | 2026-12-07T01:36:04Z | 5.516 | 1 |
| fd74ef5faf | 2026-12-07T01:36:12Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 8.184 | SAT |  | 2026-12-07T01:36:04Z | 2026-12-07T01:36:12Z | 5.906 | 1 |
| 3afaf9c681 | 2026-12-07T01:40:58Z | TOdd8_no1_7 | dp_weak_lmark:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 286.684 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:36:12Z | 2026-12-07T01:40:58Z | 280.641 | 1 |
| e994d10f15 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=1,b=3)+any | 1 | 3 | cadical195 | 0.018 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.000 | 1 |
| eae64bf82d | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.017 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.000 | 1 |
| 085f5a8cdc | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=2)+any | 2 | 2 | cadical195 | 0.037 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.031 | 1 |
| e8196744c2 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.037 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.016 | 1 |
| df317309ee | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=3)+any | 2 | 3 | cadical195 | 0.059 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.047 | 1 |
| ce970fd25c | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.069 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.047 | 1 |
| c980f04a7c | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=4)+any | 2 | 4 | cadical195 | 0.128 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.094 | 1 |
| 72e5177973 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.147 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.109 | 1 |
| ca49a7afde | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=5)+any | 2 | 5 | cadical195 | 0.262 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.219 | 1 |
| 302f45d6ed | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Arctic(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.237 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.203 | 1 |
| 8b9177f67a | 2026-12-07T01:26:00Z | TOdd8_no1_7 | rel_no_b:Arctic(d=3,b=3)+any | 3 | 3 | cadical195 | 12.486 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:26:00Z | 12.359 | 1 |
| f18710ead7 | 2026-12-07T01:30:48Z | TOdd8_no1_7 | rel_no_b:Arctic(d=4,b=4)+any | 4 | 4 | cadical195 | 300.481 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:25:47Z | 2026-12-07T01:30:48Z | 296.141 | 1 |
| 12e2133aa5 | 2026-12-07T01:31:01Z | TOdd8_no1_7 | rel_no_b:Arctic(d=5,b=5)+any | 5 | 5 | cadical195 | 301.200 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:26:00Z | 2026-12-07T01:31:01Z | 296.516 | 1 |
| 4f3c1c6f9f | 2026-12-07T01:30:48Z | TOdd8_no1_7 | rel_no_b:ArcticInt(d=2,b=3+nw1)+any | 2 | 3 | cadical195 | 0.204 | UNSAT |  | 2026-12-07T01:30:48Z | 2026-12-07T01:30:48Z | 0.125 | 1 |
| 83731a3114 | 2026-12-07T01:31:56Z | TOdd8_no1_7 | rel_no_b:ArcticInt(d=3,b=3+nw1)+any | 3 | 3 | cadical195 | 67.579 | UNSAT |  | 2026-12-07T01:30:48Z | 2026-12-07T01:31:56Z | 66.531 | 1 |
| 0e1131181a | 2026-12-07T01:35:50Z | TOdd8_no1_7 | rel_no_b:ArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 301.507 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:30:48Z | 2026-12-07T01:35:50Z | 296.781 | 1 |
| 8ba21359fa | 2026-12-07T01:35:55Z | TOdd8_no1_7 | rel_no_b:ArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 303.918 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:30:51Z | 2026-12-07T01:35:55Z | 297.188 | 1 |
| 72e991e0f5 | 2026-12-07T01:31:56Z | TOdd8_no1_7 | rel_no_b:BlockTriArctic(d=4,b=4)+any | 4 | 4 | cadical195 | 0.282 | UNSAT |  | 2026-12-07T01:31:56Z | 2026-12-07T01:31:56Z | 0.156 | 1 |
| 2f4dd593d2 | 2026-12-07T01:33:07Z | TOdd8_no1_7 | rel_no_b:BlockTriArctic(d=5,b=5)+any | 5 | 5 | cadical195 | 1.104 | UNSAT |  | 2026-12-07T01:33:05Z | 2026-12-07T01:33:07Z | 0.828 | 1 |
| 26e7068eb5 | 2026-12-07T01:31:57Z | TOdd8_no1_7 | rel_no_b:BlockTriArcticInt(d=4,b=4+nw1)+any | 4 | 4 | cadical195 | 0.946 | UNSAT |  | 2026-12-07T01:31:56Z | 2026-12-07T01:31:57Z | 0.500 | 1 |
| 7f6f6ac71f | 2026-12-07T01:33:10Z | TOdd8_no1_7 | rel_no_b:BlockTriArcticInt(d=5,b=5+nw1)+any | 5 | 5 | cadical195 | 3.279 | UNSAT |  | 2026-12-07T01:33:07Z | 2026-12-07T01:33:10Z | 2.531 | 1 |
| a76c432f30 | 2026-12-07T01:33:05Z | TOdd8_no1_7 | rel_no_b:BlockTriNat(d=4,b=4)+any | 4 | 4 | cadical195 | 124.309 | UNSAT |  | 2026-12-07T01:31:01Z | 2026-12-07T01:33:05Z | 122.719 | 1 |
| dab0326d45 | 2026-12-07T01:36:57Z | TOdd8_no1_7 | rel_no_b:BlockTriNat(d=5,b=5)+any | 5 | 5 | cadical195 | 300.641 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:31:57Z | 2026-12-07T01:36:57Z | 296.531 | 1 |
| 3a771e968a | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=1,b=3)+any | 1 | 3 | cadical195 | 0.024 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.000 | 1 |
| e925a50970 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=1,b=3)+rev+any | 1 | 3 | cadical195 | 0.018 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.000 | 1 |
| e6e769837b | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=2)+any | 2 | 2 | cadical195 | 0.036 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.016 | 1 |
| 85e48652fc | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=2)+rev+any | 2 | 2 | cadical195 | 0.032 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.000 | 1 |
| ccf308f1e3 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=3)+any | 2 | 3 | cadical195 | 0.070 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.047 | 1 |
| 7777a24c10 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=3)+rev+any | 2 | 3 | cadical195 | 0.057 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.031 | 1 |
| 8f1de51333 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=4)+any | 2 | 4 | cadical195 | 0.104 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.047 | 1 |
| 4baa350617 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=4)+rev+any | 2 | 4 | cadical195 | 0.101 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.062 | 1 |
| 28ccf49a08 | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=5)+any | 2 | 5 | cadical195 | 0.167 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.109 | 1 |
| 4c8f7ec75c | 2026-12-07T01:25:47Z | TOdd8_no1_7 | rel_no_b:Nat(d=2,b=5)+rev+any | 2 | 5 | cadical195 | 0.150 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:47Z | 0.094 | 1 |
| 279e60b835 | 2026-12-07T01:25:49Z | TOdd8_no1_7 | rel_no_b:Nat(d=3,b=3)+any | 3 | 3 | cadical195 | 2.172 | UNSAT |  | 2026-12-07T01:25:47Z | 2026-12-07T01:25:49Z | 2.078 | 1 |
| 67f4e89adc | 2026-12-07T01:30:48Z | TOdd8_no1_7 | rel_no_b:Nat(d=4,b=4)+any | 4 | 4 | cadical195 | 300.533 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:25:47Z | 2026-12-07T01:30:48Z | 296.766 | 1 |
| 46cb86fbe9 | 2026-12-07T01:30:51Z | TOdd8_no1_7 | rel_no_b:Nat(d=5,b=5)+any | 5 | 5 | cadical195 | 301.799 | TIMEOUT | cadical195 conflict budget reached timeout | 2026-12-07T01:25:50Z | 2026-12-07T01:30:51Z | 297.391 | 1 |
