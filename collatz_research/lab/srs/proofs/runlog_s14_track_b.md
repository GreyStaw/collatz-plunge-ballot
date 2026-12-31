# Stage 14 Track B Runlog (`runlog_s14_track_b.md`)

- **Start (UTC)**: `2026-12-07T01:53:44Z`
- **End (UTC)**: `2026-12-07T01:54:52Z`
- **Total Wall Time**: `67.7122 s`
- **Total Measured CPU Time (`psutil`)**: `110.3278 s`
- **Workers**: `4` (physical cores: `14`, Batch 1 guard `<= 4`)
- **Per-Target `max_time_sec`**: `19.7216 s`
- **Per-Target `median_time_sec`**: `0.0515 s`

| # | target_id | group | status | P_rat | P_neg | primary_class | start_ts | end_ts | wall_sec | cpu_sec | workers |
| ---: | :--- | :--- | :--- | ---: | ---: | :--- | :--- | :--- | ---: | ---: | ---: |
| 1 | `z086` | `YAH_baseline` | `PROVED` | N/A | N/A | `N/A` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0261 | 0.0156 | 4 |
| 2 | `zantema` | `YAH_baseline` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0236 | 0.0156 | 4 |
| 3 | `farkas_F` | `YAH_baseline` | `PROVED` | 8 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.5299 | 0.5312 | 4 |
| 4 | `T_without_0` | `YAH_T_without` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0226 | 0.0156 | 4 |
| 5 | `T_without_1` | `YAH_T_without` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0274 | 0.0156 | 4 |
| 6 | `T_without_2` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0282 | 0.0156 | 4 |
| 7 | `T_without_3` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0292 | 0.0156 | 4 |
| 8 | `T_without_4` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0285 | 0.0156 | 4 |
| 9 | `T_without_5` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0293 | 0.0156 | 4 |
| 10 | `T_without_6` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0260 | 0.0000 | 4 |
| 11 | `T_without_7` | `YAH_T_without` | `PROVED` | 14 | 34 | `trivial_1_2` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0253 | 0.0156 | 4 |
| 12 | `T_without_8` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0455 | 0.0312 | 4 |
| 13 | `T_without_9` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0451 | 0.0312 | 4 |
| 14 | `T_without_10` | `YAH_T_without` | `PROVED` | 14 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0468 | 0.0312 | 4 |
| 15 | `CEven4_no0` | `YAH_CEven4` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0332 | 0.0312 | 4 |
| 16 | `CEven4_no2` | `YAH_CEven4` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0296 | 0.0156 | 4 |
| 17 | `TOdd4_no1` | `YAH_TOdd4` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0377 | 0.0156 | 4 |
| 18 | `TOdd4_no3` | `YAH_TOdd4` | `PROVED` | 30 | inf | `pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:29Z | 0.5925 | 0.5781 | 4 |
| 19 | `CEven8_no2` | `YAH_CEven8` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0273 | 0.0156 | 4 |
| 20 | `CEven8_no4` | `YAH_CEven8` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0261 | 0.0156 | 4 |
| 21 | `CEven8_no6` | `YAH_CEven8` | `PROVED` | 30 | inf | `pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:29Z | 0.6542 | 0.6406 | 4 |
| 22 | `CEven8_no0` | `YAH_CEven8` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:30Z | 1.9088 | 1.8906 | 4 |
| 23 | `TOdd8_no3` | `YAH_TOdd8` | `PROVED` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:29Z | 0.9519 | 0.9531 | 4 |
| 24 | `TOdd8_no1_5` | `YAH_TOdd8` | `PROVED` | inf | inf | `neg_int` | 2026-12-07T01:54:29Z | 2026-12-07T01:54:29Z | 0.0277 | 0.0000 | 4 |
| 25 | `TOdd8_no1_7` | `YAH_TOdd8` | `PROVED` | 30 | 34 | `pos_rat` | 2026-12-07T01:54:29Z | 2026-12-07T01:54:29Z | 0.6734 | 0.6719 | 4 |
| 26 | `TOdd8_no1` | `YAH_TOdd8` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:29Z | 2026-12-07T01:54:34Z | 5.5147 | 5.4219 | 4 |
| 27 | `TOdd8_no5` | `YAH_TOdd8` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:29Z | 2026-12-07T01:54:33Z | 3.8084 | 3.7969 | 4 |
| 28 | `TOdd8_no7` | `YAH_TOdd8` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:29Z | 2026-12-07T01:54:49Z | 19.7216 | 19.4375 | 4 |
| 29 | `TOdd8_no5_7` | `YAH_TOdd8` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:30Z | 2026-12-07T01:54:30Z | 0.0683 | 0.0469 | 4 |
| 30 | `S_without_0` | `YAH_S_without` | `OPEN` | 22 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:30Z | 2026-12-07T01:54:31Z | 0.9773 | 0.9688 | 4 |
| 31 | `S_without_1` | `YAH_S_without` | `OPEN` | 22 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:31Z | 2026-12-07T01:54:32Z | 1.2326 | 1.2188 | 4 |
| 32 | `S_without_2` | `YAH_S_without` | `PROVED` | 22 | inf | `neg_rat` | 2026-12-07T01:54:32Z | 2026-12-07T01:54:33Z | 0.8328 | 0.7969 | 4 |
| 33 | `S_without_3` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0285 | 0.0156 | 4 |
| 34 | `S_without_4` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0182 | 0.0156 | 4 |
| 35 | `S_without_5` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0213 | 0.0000 | 4 |
| 36 | `S_without_6` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0266 | 0.0156 | 4 |
| 37 | `S_without_7` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0200 | 0.0156 | 4 |
| 38 | `S_without_8` | `YAH_S_without` | `PROVED` | 10 | 30 | `pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0234 | 0.0156 | 4 |
| 39 | `S_without_9` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.0850 | 0.0625 | 4 |
| 40 | `S_without_10` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:27Z | 0.1043 | 0.0938 | 4 |
| 41 | `S_without_11` | `YAH_S_without` | `PROVED` | 10 | 30 | `neg_int+pos_rat` | 2026-12-07T01:54:27Z | 2026-12-07T01:54:28Z | 0.0807 | 0.0625 | 4 |
| 42 | `VT_M8_Xmax` | `S13_VT_proved` | `PROVED` | 30 | inf | `pos_rat` | 2026-12-07T01:54:33Z | 2026-12-07T01:54:35Z | 1.6152 | 1.5625 | 4 |
| 43 | `VT_M8_no6all` | `S13_VT_unproved` | `OPEN` | 26 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:33Z | 2026-12-07T01:54:36Z | 2.4333 | 2.3906 | 4 |
| 44 | `VT_M16_Xmax` | `S13_VT_proved` | `PROVED` | 30 | inf | `pos_rat` | 2026-12-07T01:54:34Z | 2026-12-07T01:54:35Z | 0.3356 | 0.2969 | 4 |
| 45 | `VT_M16_no0_no6all` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:35Z | 2026-12-07T01:54:36Z | 1.6897 | 1.6406 | 4 |
| 46 | `VT_M24_min_overall` | `S13_VT_proved` | `PROVED` | 22 | inf | `pos_rat` | 2026-12-07T01:54:35Z | 2026-12-07T01:54:36Z | 0.9669 | 0.9375 | 4 |
| 47 | `VT_M24_min_overall_drop2` | `S13_VT_unproved` | `OPEN` | 22 | inf | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:37Z | 1.0181 | 0.9844 | 4 |
| 48 | `VT_M24_no6all` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0696 | 0.0625 | 4 |
| 49 | `VT_M32_min_no6all` | `S13_VT_proved` | `PROVED` | inf | inf | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0276 | 0.0156 | 4 |
| 50 | `VT_M32_min_no6all_drop9` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0321 | 0.0156 | 4 |
| 51 | `VT_M48_no0_no6all` | `S13_VT_proved` | `PROVED` | inf | inf | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0298 | 0.0156 | 4 |
| 52 | `VT_M48_min_no6all_drop3` | `S13_VT_unproved` | `OPEN` | inf | inf | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0311 | 0.0156 | 4 |
| 53 | `VT_M72_min_overall` | `S13_VT_proved` | `PROVED` | inf | inf | `none_found` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0376 | 0.0156 | 4 |
| 54 | `VT_M72_min_nondag` | `S13_VT_proved` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0384 | 0.0156 | 4 |
| 55 | `VT_M72_shrink_drop89` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `neg_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0515 | 0.0312 | 4 |
| 56 | `VT_M96_min_overall` | `S13_VT_proved` | `PROVED` | inf | inf | `none_found` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0370 | 0.0156 | 4 |
| 57 | `VT_M96_min_nondag` | `S13_VT_proved` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0388 | 0.0156 | 4 |
| 58 | `VT_M96_shrink_drop167` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `neg_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:36Z | 0.0432 | 0.0156 | 4 |
| 59 | `VT_M12_Xmax` | `S13_VT_proved` | `PROVED` | 30 | inf | `pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:38Z | 1.5050 | 1.4844 | 4 |
| 60 | `VT_M12_no0_no6all` | `S13_VT_unproved` | `OPEN` | 22 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:36Z | 2026-12-07T01:54:38Z | 1.5890 | 1.5469 | 4 |
| 61 | `VT_M36_min_no6all` | `S13_VT_proved` | `PROVED` | inf | inf | `zero_only` | 2026-12-07T01:54:37Z | 2026-12-07T01:54:37Z | 0.0283 | 0.0156 | 4 |
| 62 | `VT_M36_shrink_drop44` | `S13_VT_unproved` | `OPEN` | 30 | 34 | `pos_rat` | 2026-12-07T01:54:37Z | 2026-12-07T01:54:37Z | 0.0479 | 0.0312 | 4 |
| 63 | `G_T_sc4_1` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 8 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:37Z | 2026-12-07T01:54:37Z | 0.7552 | 0.7344 | 4 |
| 64 | `G_T_sc5_1` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 6 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:37Z | 2026-12-07T01:54:38Z | 0.7362 | 0.7031 | 4 |
| 65 | `G_T_sc5_2` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 6 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:38Z | 2026-12-07T01:54:38Z | 0.7383 | 0.7188 | 4 |
| 66 | `G_T_sc6_1` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 7 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:38Z | 2026-12-07T01:54:39Z | 0.7619 | 0.7500 | 4 |
| 67 | `G_m3_1_4_4` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 8 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:38Z | 2026-12-07T01:54:39Z | 0.8119 | 0.7969 | 4 |
| 68 | `G_m4_1_6_1_5` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 8 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:38Z | 2026-12-07T01:54:39Z | 1.0457 | 1.0312 | 4 |
| 69 | `G_m4_1_5_1_6` | `Aux_D3_and_YAH_maps` | `PROVED_b` | 8 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:39Z | 2026-12-07T01:54:39Z | 0.8289 | 0.8125 | 4 |
| 70 | `G_T_sc3_2` | `Aux_D3_and_YAH_maps` | `PROVED_d` | 7 | 30_bounded_init | `neg_int` | 2026-12-07T01:54:39Z | 2026-12-07T01:54:40Z | 0.6376 | 0.6250 | 4 |
| 71 | `Aux_Farkas_F_map` | `Aux_D3_and_YAH_maps` | `PROVED` | 7 | 30_bounded_init | `neg_int+pos_rat` | 2026-12-07T01:54:39Z | 2026-12-07T01:54:40Z | 0.6401 | 0.6250 | 4 |
| 72 | `Aux_L_hybrid` | `Aux_D3_and_YAH_maps` | `OPEN` | 14 | 34 | `neg_int+pos_rat` | 2026-12-07T01:54:28Z | 2026-12-07T01:54:28Z | 0.0402 | 0.0312 | 4 |
| 73 | `Aux_Mahler_M` | `Aux_D3_and_YAH_maps` | `OPEN` | 20 | inf | `neg_rat` | 2026-12-07T01:54:39Z | 2026-12-07T01:54:52Z | 12.3574 | 12.1719 | 4 |
| 74 | `Aux_Erdos_E` | `Aux_D3_and_YAH_maps` | `OPEN` | 14 | inf | `neg_rat` | 2026-12-07T01:54:40Z | 2026-12-07T01:54:40Z | 0.1640 | 0.1406 | 4 |
