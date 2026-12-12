import PackingCertificatePart4

namespace PackingSeven

private theorem frontier_four : frontier 4 [] = [
  [3, 1, 2, 1], [4, 1, 2, 1], [5, 1, 2, 1], [1, 3, 2, 1], [4, 3, 2, 1],
  [5, 3, 2, 1], [1, 4, 2, 1], [3, 4, 2, 1], [5, 4, 2, 1], [1, 5, 2, 1],
  [3, 5, 2, 1], [4, 5, 2, 1], [2, 1, 3, 1], [4, 1, 3, 1], [5, 1, 3, 1],
  [1, 2, 3, 1], [4, 2, 3, 1], [5, 2, 3, 1], [1, 4, 3, 1], [2, 4, 3, 1],
  [5, 4, 3, 1], [1, 5, 3, 1], [2, 5, 3, 1], [4, 5, 3, 1], [2, 1, 4, 1],
  [3, 1, 4, 1], [5, 1, 4, 1], [1, 2, 4, 1], [3, 2, 4, 1], [5, 2, 4, 1],
  [1, 3, 4, 1], [2, 3, 4, 1], [5, 3, 4, 1], [1, 5, 4, 1], [2, 5, 4, 1],
  [3, 5, 4, 1], [2, 1, 5, 1], [3, 1, 5, 1], [4, 1, 5, 1], [1, 2, 5, 1],
  [3, 2, 5, 1], [4, 2, 5, 1], [1, 3, 5, 1], [2, 3, 5, 1], [4, 3, 5, 1],
  [1, 4, 5, 1], [2, 4, 5, 1], [3, 4, 5, 1], [1, 3, 1, 2], [2, 3, 1, 2],
  [4, 3, 1, 2], [5, 3, 1, 2], [1, 4, 1, 2], [2, 4, 1, 2], [3, 4, 1, 2],
  [5, 4, 1, 2], [1, 5, 1, 2], [2, 5, 1, 2], [3, 5, 1, 2], [4, 5, 1, 2],
  [2, 1, 3, 2], [4, 1, 3, 2], [5, 1, 3, 2], [1, 4, 3, 2], [2, 4, 3, 2],
  [5, 4, 3, 2], [1, 5, 3, 2], [2, 5, 3, 2], [4, 5, 3, 2], [2, 1, 4, 2],
  [3, 1, 4, 2], [5, 1, 4, 2], [1, 3, 4, 2], [2, 3, 4, 2], [5, 3, 4, 2],
  [1, 5, 4, 2], [2, 5, 4, 2], [3, 5, 4, 2], [2, 1, 5, 2], [3, 1, 5, 2],
  [4, 1, 5, 2], [1, 3, 5, 2], [2, 3, 5, 2], [4, 3, 5, 2], [1, 4, 5, 2],
  [2, 4, 5, 2], [3, 4, 5, 2], [1, 2, 1, 3], [4, 2, 1, 3], [5, 2, 1, 3],
  [1, 4, 1, 3], [2, 4, 1, 3], [5, 4, 1, 3], [1, 5, 1, 3], [2, 5, 1, 3],
  [4, 5, 1, 3], [4, 1, 2, 3], [5, 1, 2, 3], [1, 4, 2, 3], [5, 4, 2, 3],
  [1, 5, 2, 3], [4, 5, 2, 3], [2, 1, 4, 3], [5, 1, 4, 3], [1, 2, 4, 3],
  [5, 2, 4, 3], [1, 5, 4, 3], [2, 5, 4, 3], [2, 1, 5, 3], [4, 1, 5, 3],
  [1, 2, 5, 3], [4, 2, 5, 3], [1, 4, 5, 3], [2, 4, 5, 3], [1, 2, 1, 4],
  [3, 2, 1, 4], [5, 2, 1, 4], [1, 3, 1, 4], [2, 3, 1, 4], [5, 3, 1, 4],
  [1, 5, 1, 4], [2, 5, 1, 4], [3, 5, 1, 4], [3, 1, 2, 4], [5, 1, 2, 4],
  [1, 3, 2, 4], [5, 3, 2, 4], [1, 5, 2, 4], [3, 5, 2, 4], [2, 1, 3, 4],
  [5, 1, 3, 4], [1, 2, 3, 4], [5, 2, 3, 4], [1, 5, 3, 4], [2, 5, 3, 4],
  [2, 1, 5, 4], [3, 1, 5, 4], [1, 2, 5, 4], [3, 2, 5, 4], [1, 3, 5, 4],
  [2, 3, 5, 4], [1, 2, 1, 5], [3, 2, 1, 5], [4, 2, 1, 5], [1, 3, 1, 5],
  [2, 3, 1, 5], [4, 3, 1, 5], [1, 4, 1, 5], [2, 4, 1, 5], [3, 4, 1, 5],
  [3, 1, 2, 5], [4, 1, 2, 5], [1, 3, 2, 5], [4, 3, 2, 5], [1, 4, 2, 5],
  [3, 4, 2, 5], [2, 1, 3, 5], [4, 1, 3, 5], [1, 2, 3, 5], [4, 2, 3, 5],
  [1, 4, 3, 5], [2, 4, 3, 5], [2, 1, 4, 5], [3, 1, 4, 5], [1, 2, 4, 5],
  [3, 2, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5]
] := by decide

theorem finiteObstruction : noContinuation 23 [] = true := by
  apply from_frontier (n := 19) 4 []
  rw [frontier_four]
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4123
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5123
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1423
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5423
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1523
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4523
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2143
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5143
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1243
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5243
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1543
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2543
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2153
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4153
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1253
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4253
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1453
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2453
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3124
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5124
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1324
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5324
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1524
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3524
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2134
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5134
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1234
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5234
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1534
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2534
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2154
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3154
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1254
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3254
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1354
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2354
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3125
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4125
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1325
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4325
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1425
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3425
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2135
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4135
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1235
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4235
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1435
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2435
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2145
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3145
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1245
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3245
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1345
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2345
  exact (List.not_mem_nil hq).elim

end PackingSeven
