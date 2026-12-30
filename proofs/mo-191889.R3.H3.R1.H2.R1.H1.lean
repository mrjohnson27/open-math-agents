import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
import Mathlib

-- Credit: @benfavre
-- Kernel evaluation of the prime index over the whole block range, in 4096-wide
-- blocks joined by block_sound. Idiom follows the sibling range proofs.

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.onIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.onIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 125000 12 = true := by decide +kernel
private theorem c1 : B 129096 12 = true := by decide +kernel
private theorem c2 : B 133192 12 = true := by decide +kernel
private theorem c3 : B 137288 12 = true := by decide +kernel
private theorem c4 : B 141384 12 = true := by decide +kernel
private theorem c5 : B 145480 12 = true := by decide +kernel
private theorem c6 : B 149576 12 = true := by decide +kernel
private theorem c7 : B 153672 12 = true := by decide +kernel
private theorem c8 : B 157768 12 = true := by decide +kernel
private theorem c9 : B 161864 12 = true := by decide +kernel
private theorem c10 : B 165960 12 = true := by decide +kernel
private theorem c11 : B 170056 12 = true := by decide +kernel
private theorem c12 : B 174152 12 = true := by decide +kernel
private theorem c13 : B 178248 12 = true := by decide +kernel
private theorem c14 : B 182344 12 = true := by decide +kernel
private theorem c15 : B 186440 12 = true := by decide +kernel
private theorem c16 : B 190536 12 = true := by decide +kernel
private theorem c17 : B 194632 12 = true := by decide +kernel
private theorem c18 : B 198728 12 = true := by decide +kernel
private theorem c19 : B 202824 12 = true := by decide +kernel
private theorem c20 : B 206920 12 = true := by decide +kernel
private theorem c21 : B 211016 12 = true := by decide +kernel
private theorem c22 : B 215112 12 = true := by decide +kernel
private theorem c23 : B 219208 12 = true := by decide +kernel
private theorem c24 : B 223304 12 = true := by decide +kernel
private theorem c25 : B 227400 12 = true := by decide +kernel
private theorem c26 : B 231496 12 = true := by decide +kernel
private theorem c27 : B 235592 12 = true := by decide +kernel
private theorem c28 : B 239688 12 = true := by decide +kernel
private theorem c29 : B 243784 12 = true := by decide +kernel
private theorem c30 : B 247880 12 = true := by decide +kernel
private theorem c31 : B 251976 12 = true := by decide +kernel
private theorem c32 : B 256072 12 = true := by decide +kernel
private theorem c33 : B 260168 12 = true := by decide +kernel
private theorem c34 : B 264264 12 = true := by decide +kernel
private theorem c35 : B 268360 12 = true := by decide +kernel
private theorem c36 : B 272456 12 = true := by decide +kernel
private theorem c37 : B 276552 12 = true := by decide +kernel
private theorem c38 : B 280648 12 = true := by decide +kernel
private theorem c39 : B 284744 12 = true := by decide +kernel
private theorem c40 : B 288840 12 = true := by decide +kernel
private theorem c41 : B 292936 12 = true := by decide +kernel
private theorem c42 : B 297032 12 = true := by decide +kernel
private theorem c43 : B 301128 12 = true := by decide +kernel
private theorem c44 : B 305224 12 = true := by decide +kernel
private theorem c45 : B 309320 12 = true := by decide +kernel
private theorem c46 : B 313416 12 = true := by decide +kernel
private theorem c47 : B 317512 12 = true := by decide +kernel
private theorem c48 : B 321608 12 = true := by decide +kernel
private theorem c49 : B 325704 12 = true := by decide +kernel
private theorem c50 : B 329800 12 = true := by decide +kernel
private theorem c51 : B 333896 12 = true := by decide +kernel
private theorem c52 : B 337992 12 = true := by decide +kernel
private theorem c53 : B 342088 12 = true := by decide +kernel
private theorem c54 : B 346184 12 = true := by decide +kernel
private theorem c55 : B 350280 12 = true := by decide +kernel
private theorem c56 : B 354376 12 = true := by decide +kernel
private theorem c57 : B 358472 12 = true := by decide +kernel
private theorem c58 : B 362568 12 = true := by decide +kernel
private theorem c59 : B 366664 12 = true := by decide +kernel
private theorem c60 : B 370760 12 = true := by decide +kernel
private theorem c61 : B 374856 12 = true := by decide +kernel
private theorem c62 : B 378952 12 = true := by decide +kernel
private theorem c63 : B 383048 12 = true := by decide +kernel
private theorem c64 : B 387144 12 = true := by decide +kernel
private theorem c65 : B 391240 12 = true := by decide +kernel
private theorem c66 : B 395336 12 = true := by decide +kernel
private theorem c67 : B 399432 12 = true := by decide +kernel
private theorem c68 : B 403528 12 = true := by decide +kernel
private theorem c69 : B 407624 12 = true := by decide +kernel
private theorem c70 : B 411720 12 = true := by decide +kernel
private theorem c71 : B 415816 12 = true := by decide +kernel
private theorem c72 : B 419912 12 = true := by decide +kernel
private theorem c73 : B 424008 12 = true := by decide +kernel
private theorem c74 : B 428104 12 = true := by decide +kernel
private theorem c75 : B 432200 12 = true := by decide +kernel
private theorem c76 : B 436296 12 = true := by decide +kernel
private theorem c77 : B 440392 12 = true := by decide +kernel
private theorem c78 : B 444488 12 = true := by decide +kernel
private theorem c79 : B 448584 12 = true := by decide +kernel
private theorem c80 : B 452680 12 = true := by decide +kernel
private theorem c81 : B 456776 12 = true := by decide +kernel
private theorem c82 : B 460872 12 = true := by decide +kernel
private theorem c83 : B 464968 12 = true := by decide +kernel
private theorem c84 : B 469064 12 = true := by decide +kernel
private theorem c85 : B 473160 12 = true := by decide +kernel
private theorem c86 : B 477256 12 = true := by decide +kernel
private theorem c87 : B 481352 12 = true := by decide +kernel
private theorem c88 : B 485448 12 = true := by decide +kernel
private theorem c89 : B 489544 12 = true := by decide +kernel
private theorem c90 : B 493640 12 = true := by decide +kernel
private theorem c91 : B 497736 12 = true := by decide +kernel
private theorem c92 : B 501832 12 = true := by decide +kernel
private theorem c93 : B 505928 12 = true := by decide +kernel
private theorem c94 : B 510024 12 = true := by decide +kernel
private theorem c95 : B 514120 12 = true := by decide +kernel
private theorem c96 : B 518216 12 = true := by decide +kernel
private theorem c97 : B 522312 12 = true := by decide +kernel
private theorem c98 : B 526408 12 = true := by decide +kernel
private theorem c99 : B 530504 12 = true := by decide +kernel
private theorem c100 : B 534600 12 = true := by decide +kernel
private theorem c101 : B 538696 12 = true := by decide +kernel
private theorem c102 : B 542792 12 = true := by decide +kernel
private theorem c103 : B 546888 12 = true := by decide +kernel
private theorem c104 : B 550984 12 = true := by decide +kernel
private theorem c105 : B 555080 12 = true := by decide +kernel
private theorem c106 : B 559176 12 = true := by decide +kernel
private theorem c107 : B 563272 12 = true := by decide +kernel
private theorem c108 : B 567368 12 = true := by decide +kernel
private theorem c109 : B 571464 12 = true := by decide +kernel
private theorem c110 : B 575560 12 = true := by decide +kernel
private theorem c111 : B 579656 12 = true := by decide +kernel
private theorem c112 : B 583752 12 = true := by decide +kernel
private theorem c113 : B 587848 12 = true := by decide +kernel
private theorem c114 : B 591944 12 = true := by decide +kernel
private theorem c115 : B 596040 12 = true := by decide +kernel
private theorem c116 : B 600136 12 = true := by decide +kernel
private theorem c117 : B 604232 12 = true := by decide +kernel
private theorem c118 : B 608328 12 = true := by decide +kernel
private theorem c119 : B 612424 12 = true := by decide +kernel
private theorem c120 : B 616520 12 = true := by decide +kernel
private theorem c121 : B 620616 12 = true := by decide +kernel
private theorem c122 : B 624712 12 = true := by decide +kernel
private theorem c123 : B 628808 12 = true := by decide +kernel
private theorem c124 : B 632904 12 = true := by decide +kernel
private theorem c125 : B 637000 12 = true := by decide +kernel
private theorem c126 : B 641096 12 = true := by decide +kernel
private theorem c127 : B 645192 12 = true := by decide +kernel
private theorem c128 : B 649288 12 = true := by decide +kernel
private theorem c129 : B 653384 12 = true := by decide +kernel
private theorem c130 : B 657480 12 = true := by decide +kernel
private theorem c131 : B 661576 12 = true := by decide +kernel
private theorem c132 : B 665672 12 = true := by decide +kernel
private theorem c133 : B 669768 12 = true := by decide +kernel
private theorem c134 : B 673864 12 = true := by decide +kernel
private theorem c135 : B 677960 12 = true := by decide +kernel
private theorem c136 : B 682056 12 = true := by decide +kernel
private theorem c137 : B 686152 12 = true := by decide +kernel
private theorem c138 : B 690248 12 = true := by decide +kernel
private theorem c139 : B 694344 12 = true := by decide +kernel
private theorem c140 : B 698440 12 = true := by decide +kernel
private theorem c141 : B 702536 12 = true := by decide +kernel
private theorem c142 : B 706632 12 = true := by decide +kernel
private theorem c143 : B 710728 12 = true := by decide +kernel
private theorem c144 : B 714824 12 = true := by decide +kernel
private theorem c145 : B 718920 12 = true := by decide +kernel
private theorem c146 : B 723016 12 = true := by decide +kernel
private theorem c147 : B 727112 12 = true := by decide +kernel
private theorem c148 : B 731208 12 = true := by decide +kernel
private theorem c149 : B 735304 12 = true := by decide +kernel
private theorem c150 : B 739400 12 = true := by decide +kernel
private theorem c151 : B 743496 12 = true := by decide +kernel
private theorem c152 : B 747592 12 = true := by decide +kernel
private theorem c153 : B 751688 12 = true := by decide +kernel
private theorem c154 : B 755784 12 = true := by decide +kernel
private theorem c155 : B 759880 12 = true := by decide +kernel
private theorem c156 : B 763976 12 = true := by decide +kernel
private theorem c157 : B 768072 12 = true := by decide +kernel
private theorem c158 : B 772168 12 = true := by decide +kernel
private theorem c159 : B 776264 12 = true := by decide +kernel
private theorem c160 : B 780360 12 = true := by decide +kernel
private theorem c161 : B 784456 12 = true := by decide +kernel
private theorem c162 : B 788552 12 = true := by decide +kernel
private theorem c163 : B 792648 12 = true := by decide +kernel
private theorem c164 : B 796744 12 = true := by decide +kernel
private theorem c165 : B 800840 12 = true := by decide +kernel
private theorem c166 : B 804936 12 = true := by decide +kernel
private theorem c167 : B 809032 12 = true := by decide +kernel
private theorem c168 : B 813128 12 = true := by decide +kernel
private theorem c169 : B 817224 12 = true := by decide +kernel
private theorem c170 : B 821320 12 = true := by decide +kernel
private theorem c171 : B 825416 12 = true := by decide +kernel
private theorem c172 : B 829512 12 = true := by decide +kernel
private theorem c173 : B 833608 12 = true := by decide +kernel
private theorem c174 : B 837704 12 = true := by decide +kernel
private theorem c175 : B 841800 12 = true := by decide +kernel
private theorem c176 : B 845896 12 = true := by decide +kernel
private theorem c177 : B 849992 12 = true := by decide +kernel
private theorem c178 : B 854088 12 = true := by decide +kernel
private theorem c179 : B 858184 12 = true := by decide +kernel
private theorem c180 : B 862280 12 = true := by decide +kernel
private theorem c181 : B 866376 12 = true := by decide +kernel
private theorem c182 : B 870472 12 = true := by decide +kernel
private theorem c183 : B 874568 12 = true := by decide +kernel
private theorem c184 : B 878664 12 = true := by decide +kernel
private theorem c185 : B 882760 12 = true := by decide +kernel
private theorem c186 : B 886856 12 = true := by decide +kernel
private theorem c187 : B 890952 12 = true := by decide +kernel
private theorem c188 : B 895048 12 = true := by decide +kernel
private theorem c189 : B 899144 12 = true := by decide +kernel
private theorem c190 : B 903240 12 = true := by decide +kernel
private theorem c191 : B 907336 12 = true := by decide +kernel
private theorem c192 : B 911432 12 = true := by decide +kernel
private theorem c193 : B 915528 12 = true := by decide +kernel
private theorem c194 : B 919624 12 = true := by decide +kernel
private theorem c195 : B 923720 12 = true := by decide +kernel
private theorem c196 : B 927816 12 = true := by decide +kernel
private theorem c197 : B 931912 12 = true := by decide +kernel
private theorem c198 : B 936008 12 = true := by decide +kernel
private theorem c199 : B 940104 12 = true := by decide +kernel
private theorem c200 : B 944200 12 = true := by decide +kernel
private theorem c201 : B 948296 12 = true := by decide +kernel
private theorem c202 : B 952392 12 = true := by decide +kernel
private theorem c203 : B 956488 12 = true := by decide +kernel
private theorem c204 : B 960584 12 = true := by decide +kernel
private theorem c205 : B 964680 12 = true := by decide +kernel
private theorem c206 : B 968776 12 = true := by decide +kernel
private theorem c207 : B 972872 12 = true := by decide +kernel
private theorem c208 : B 976968 12 = true := by decide +kernel
private theorem c209 : B 981064 12 = true := by decide +kernel
private theorem c210 : B 985160 12 = true := by decide +kernel
private theorem c211 : B 989256 12 = true := by decide +kernel
private theorem c212 : B 993352 12 = true := by decide +kernel
private theorem c213 : B 997448 12 = true := by decide +kernel
private theorem c214 : B 1001544 12 = true := by decide +kernel
private theorem c215 : B 1005640 12 = true := by decide +kernel
private theorem c216 : B 1009736 12 = true := by decide +kernel
private theorem c217 : B 1013832 12 = true := by decide +kernel
private theorem c218 : B 1017928 12 = true := by decide +kernel
private theorem c219 : B 1022024 12 = true := by decide +kernel
private theorem c220 : B 1026120 12 = true := by decide +kernel
private theorem c221 : B 1030216 12 = true := by decide +kernel
private theorem c222 : B 1034312 12 = true := by decide +kernel
private theorem c223 : B 1038408 12 = true := by decide +kernel
private theorem c224 : B 1042504 12 = true := by decide +kernel
private theorem c225 : B 1046600 12 = true := by decide +kernel
private theorem c226 : B 1050696 12 = true := by decide +kernel
private theorem c227 : B 1054792 12 = true := by decide +kernel
private theorem c228 : B 1058888 12 = true := by decide +kernel
private theorem c229 : B 1062984 12 = true := by decide +kernel
private theorem c230 : B 1067080 12 = true := by decide +kernel
private theorem c231 : B 1071176 12 = true := by decide +kernel
private theorem c232 : B 1075272 12 = true := by decide +kernel
private theorem c233 : B 1079368 12 = true := by decide +kernel
private theorem c234 : B 1083464 12 = true := by decide +kernel
private theorem c235 : B 1087560 12 = true := by decide +kernel
private theorem c236 : B 1091656 12 = true := by decide +kernel
private theorem c237 : B 1095752 12 = true := by decide +kernel
private theorem c238 : B 1099848 12 = true := by decide +kernel
private theorem c239 : B 1103944 12 = true := by decide +kernel
private theorem c240 : B 1108040 12 = true := by decide +kernel
private theorem c241 : B 1112136 12 = true := by decide +kernel
private theorem c242 : B 1116232 12 = true := by decide +kernel
private theorem c243 : B 1120328 12 = true := by decide +kernel
private theorem c244 : B 1124424 12 = true := by decide +kernel
private theorem c245 : B 1128520 12 = true := by decide +kernel
private theorem c246 : B 1132616 12 = true := by decide +kernel
private theorem c247 : B 1136712 12 = true := by decide +kernel
private theorem c248 : B 1140808 12 = true := by decide +kernel
private theorem c249 : B 1144904 12 = true := by decide +kernel
private theorem c250 : B 1149000 12 = true := by decide +kernel
private theorem c251 : B 1153096 12 = true := by decide +kernel
private theorem c252 : B 1157192 12 = true := by decide +kernel
private theorem c253 : B 1161288 12 = true := by decide +kernel
private theorem c254 : B 1165384 12 = true := by decide +kernel
private theorem c255 : B 1169480 12 = true := by decide +kernel
private theorem c256 : B 1173576 12 = true := by decide +kernel
private theorem c257 : B 1177672 12 = true := by decide +kernel
private theorem c258 : B 1181768 12 = true := by decide +kernel
private theorem c259 : B 1185864 12 = true := by decide +kernel
private theorem c260 : B 1189960 12 = true := by decide +kernel
private theorem c261 : B 1194056 12 = true := by decide +kernel
private theorem c262 : B 1198152 12 = true := by decide +kernel
private theorem c263 : B 1202248 12 = true := by decide +kernel
private theorem c264 : B 1206344 12 = true := by decide +kernel
private theorem c265 : B 1210440 12 = true := by decide +kernel
private theorem c266 : B 1214536 12 = true := by decide +kernel
private theorem c267 : B 1218632 12 = true := by decide +kernel
private theorem c268 : B 1222728 12 = true := by decide +kernel
private theorem c269 : B 1226824 12 = true := by decide +kernel
private theorem c270 : B 1230920 12 = true := by decide +kernel
private theorem c271 : B 1235016 12 = true := by decide +kernel
private theorem c272 : B 1239112 12 = true := by decide +kernel
private theorem c273 : B 1243208 12 = true := by decide +kernel
private theorem c274 : B 1247304 12 = true := by decide +kernel
private theorem c275 : B 1251400 12 = true := by decide +kernel
private theorem c276 : B 1255496 12 = true := by decide +kernel
private theorem c277 : B 1259592 12 = true := by decide +kernel
private theorem c278 : B 1263688 12 = true := by decide +kernel
private theorem c279 : B 1267784 12 = true := by decide +kernel
private theorem c280 : B 1271880 12 = true := by decide +kernel
private theorem c281 : B 1275976 12 = true := by decide +kernel
private theorem c282 : B 1280072 12 = true := by decide +kernel
private theorem c283 : B 1284168 12 = true := by decide +kernel
private theorem c284 : B 1288264 12 = true := by decide +kernel
private theorem c285 : B 1292360 12 = true := by decide +kernel
private theorem c286 : B 1296456 12 = true := by decide +kernel
private theorem c287 : B 1300552 12 = true := by decide +kernel
private theorem c288 : B 1304648 12 = true := by decide +kernel
private theorem c289 : B 1308744 12 = true := by decide +kernel
private theorem c290 : B 1312840 12 = true := by decide +kernel
private theorem c291 : B 1316936 12 = true := by decide +kernel
private theorem c292 : B 1321032 12 = true := by decide +kernel
private theorem c293 : B 1325128 12 = true := by decide +kernel
private theorem c294 : B 1329224 12 = true := by decide +kernel
private theorem c295 : B 1333320 12 = true := by decide +kernel
private theorem c296 : B 1337416 12 = true := by decide +kernel
private theorem c297 : B 1341512 12 = true := by decide +kernel
private theorem c298 : B 1345608 12 = true := by decide +kernel
private theorem c299 : B 1349704 12 = true := by decide +kernel
private theorem c300 : B 1353800 12 = true := by decide +kernel
private theorem c301 : B 1357896 12 = true := by decide +kernel
private theorem c302 : B 1361992 12 = true := by decide +kernel
private theorem c303 : B 1366088 12 = true := by decide +kernel
private theorem c304 : B 1370184 12 = true := by decide +kernel
private theorem c305 : B 1374280 12 = true := by decide +kernel
private theorem c306 : B 1378376 12 = true := by decide +kernel
private theorem c307 : B 1382472 12 = true := by decide +kernel
private theorem c308 : B 1386568 12 = true := by decide +kernel
private theorem c309 : B 1390664 12 = true := by decide +kernel
private theorem c310 : B 1394760 12 = true := by decide +kernel
private theorem c311 : B 1398856 12 = true := by decide +kernel
private theorem c312 : B 1402952 12 = true := by decide +kernel
private theorem c313 : B 1407048 12 = true := by decide +kernel
private theorem c314 : B 1411144 12 = true := by decide +kernel
private theorem c315 : B 1415240 12 = true := by decide +kernel
private theorem c316 : B 1419336 12 = true := by decide +kernel
private theorem c317 : B 1423432 12 = true := by decide +kernel
private theorem c318 : B 1427528 12 = true := by decide +kernel
private theorem c319 : B 1431624 12 = true := by decide +kernel
private theorem c320 : B 1435720 12 = true := by decide +kernel
private theorem c321 : B 1439816 12 = true := by decide +kernel
private theorem c322 : B 1443912 12 = true := by decide +kernel
private theorem c323 : B 1448008 12 = true := by decide +kernel
private theorem c324 : B 1452104 12 = true := by decide +kernel
private theorem c325 : B 1456200 12 = true := by decide +kernel
private theorem c326 : B 1460296 12 = true := by decide +kernel
private theorem c327 : B 1464392 12 = true := by decide +kernel
private theorem c328 : B 1468488 12 = true := by decide +kernel
private theorem c329 : B 1472584 12 = true := by decide +kernel
private theorem c330 : B 1476680 12 = true := by decide +kernel
private theorem c331 : B 1480776 12 = true := by decide +kernel
private theorem c332 : B 1484872 12 = true := by decide +kernel
private theorem c333 : B 1488968 12 = true := by decide +kernel
private theorem c334 : B 1493064 12 = true := by decide +kernel
private theorem c335 : B 1497160 12 = true := by decide +kernel
private theorem c336 : B 1501256 12 = true := by decide +kernel
private theorem c337 : B 1505352 12 = true := by decide +kernel
private theorem c338 : B 1509448 12 = true := by decide +kernel
private theorem c339 : B 1513544 12 = true := by decide +kernel
private theorem c340 : B 1517640 12 = true := by decide +kernel
private theorem c341 : B 1521736 12 = true := by decide +kernel
private theorem c342 : B 1525832 12 = true := by decide +kernel
private theorem c343 : B 1529928 12 = true := by decide +kernel
private theorem c344 : B 1534024 12 = true := by decide +kernel
private theorem c345 : B 1538120 12 = true := by decide +kernel
private theorem c346 : B 1542216 12 = true := by decide +kernel
private theorem c347 : B 1546312 12 = true := by decide +kernel
private theorem c348 : B 1550408 12 = true := by decide +kernel
private theorem c349 : B 1554504 12 = true := by decide +kernel
private theorem c350 : B 1558600 12 = true := by decide +kernel
private theorem c351 : B 1562696 12 = true := by decide +kernel
private theorem c352 : B 1566792 12 = true := by decide +kernel
private theorem c353 : B 1570888 12 = true := by decide +kernel
private theorem c354 : B 1574984 12 = true := by decide +kernel
private theorem c355 : B 1579080 12 = true := by decide +kernel
private theorem c356 : B 1583176 12 = true := by decide +kernel
private theorem c357 : B 1587272 12 = true := by decide +kernel
private theorem c358 : B 1591368 12 = true := by decide +kernel
private theorem c359 : B 1595464 12 = true := by decide +kernel
private theorem c360 : B 1599560 12 = true := by decide +kernel
private theorem c361 : B 1603656 12 = true := by decide +kernel
private theorem c362 : B 1607752 12 = true := by decide +kernel
private theorem c363 : B 1611848 12 = true := by decide +kernel
private theorem c364 : B 1615944 12 = true := by decide +kernel
private theorem c365 : B 1620040 12 = true := by decide +kernel
private theorem c366 : B 1624136 12 = true := by decide +kernel
private theorem c367 : B 1628232 12 = true := by decide +kernel
private theorem c368 : B 1632328 12 = true := by decide +kernel
private theorem c369 : B 1636424 12 = true := by decide +kernel
private theorem c370 : B 1640520 12 = true := by decide +kernel
private theorem c371 : B 1644616 12 = true := by decide +kernel
private theorem c372 : B 1648712 12 = true := by decide +kernel
private theorem c373 : B 1652808 12 = true := by decide +kernel
private theorem c374 : B 1656904 12 = true := by decide +kernel
private theorem c375 : B 1661000 12 = true := by decide +kernel
private theorem c376 : B 1665096 12 = true := by decide +kernel
private theorem c377 : B 1669192 12 = true := by decide +kernel
private theorem c378 : B 1673288 12 = true := by decide +kernel
private theorem c379 : B 1677384 12 = true := by decide +kernel
private theorem c380 : B 1681480 12 = true := by decide +kernel
private theorem c381 : B 1685576 12 = true := by decide +kernel
private theorem c382 : B 1689672 12 = true := by decide +kernel
private theorem c383 : B 1693768 12 = true := by decide +kernel
private theorem c384 : B 1697864 12 = true := by decide +kernel
private theorem c385 : B 1701960 12 = true := by decide +kernel
private theorem c386 : B 1706056 12 = true := by decide +kernel
private theorem c387 : B 1710152 12 = true := by decide +kernel
private theorem c388 : B 1714248 12 = true := by decide +kernel
private theorem c389 : B 1718344 12 = true := by decide +kernel
private theorem c390 : B 1722440 12 = true := by decide +kernel
private theorem c391 : B 1726536 12 = true := by decide +kernel
private theorem c392 : B 1730632 12 = true := by decide +kernel
private theorem c393 : B 1734728 12 = true := by decide +kernel
private theorem c394 : B 1738824 12 = true := by decide +kernel
private theorem c395 : B 1742920 12 = true := by decide +kernel
private theorem c396 : B 1747016 12 = true := by decide +kernel
private theorem c397 : B 1751112 12 = true := by decide +kernel
private theorem c398 : B 1755208 12 = true := by decide +kernel
private theorem c399 : B 1759304 12 = true := by decide +kernel
private theorem c400 : B 1763400 12 = true := by decide +kernel
private theorem c401 : B 1767496 12 = true := by decide +kernel
private theorem c402 : B 1771592 12 = true := by decide +kernel
private theorem c403 : B 1775688 12 = true := by decide +kernel
private theorem c404 : B 1779784 12 = true := by decide +kernel
private theorem c405 : B 1783880 12 = true := by decide +kernel
private theorem c406 : B 1787976 12 = true := by decide +kernel
private theorem c407 : B 1792072 12 = true := by decide +kernel
private theorem c408 : B 1796168 12 = true := by decide +kernel
private theorem c409 : B 1800264 12 = true := by decide +kernel
private theorem c410 : B 1804360 12 = true := by decide +kernel
private theorem c411 : B 1808456 12 = true := by decide +kernel
private theorem c412 : B 1812552 12 = true := by decide +kernel
private theorem c413 : B 1816648 12 = true := by decide +kernel
private theorem c414 : B 1820744 12 = true := by decide +kernel
private theorem c415 : B 1824840 12 = true := by decide +kernel
private theorem c416 : B 1828936 12 = true := by decide +kernel
private theorem c417 : B 1833032 12 = true := by decide +kernel
private theorem c418 : B 1837128 12 = true := by decide +kernel
private theorem c419 : B 1841224 12 = true := by decide +kernel
private theorem c420 : B 1845320 12 = true := by decide +kernel
private theorem c421 : B 1849416 12 = true := by decide +kernel
private theorem c422 : B 1853512 12 = true := by decide +kernel
private theorem c423 : B 1857608 12 = true := by decide +kernel
private theorem c424 : B 1861704 12 = true := by decide +kernel
private theorem c425 : B 1865800 12 = true := by decide +kernel
private theorem c426 : B 1869896 12 = true := by decide +kernel
private theorem c427 : B 1873992 12 = true := by decide +kernel
private theorem c428 : B 1878088 12 = true := by decide +kernel
private theorem c429 : B 1882184 12 = true := by decide +kernel
private theorem c430 : B 1886280 12 = true := by decide +kernel
private theorem c431 : B 1890376 12 = true := by decide +kernel
private theorem c432 : B 1894472 12 = true := by decide +kernel
private theorem c433 : B 1898568 12 = true := by decide +kernel
private theorem c434 : B 1902664 12 = true := by decide +kernel
private theorem c435 : B 1906760 12 = true := by decide +kernel
private theorem c436 : B 1910856 12 = true := by decide +kernel
private theorem c437 : B 1914952 12 = true := by decide +kernel
private theorem c438 : B 1919048 12 = true := by decide +kernel
private theorem c439 : B 1923144 12 = true := by decide +kernel
private theorem c440 : B 1927240 12 = true := by decide +kernel
private theorem c441 : B 1931336 12 = true := by decide +kernel
private theorem c442 : B 1935432 12 = true := by decide +kernel
private theorem c443 : B 1939528 12 = true := by decide +kernel
private theorem c444 : B 1943624 12 = true := by decide +kernel
private theorem c445 : B 1947720 12 = true := by decide +kernel
private theorem c446 : B 1951816 12 = true := by decide +kernel
private theorem c447 : B 1955912 12 = true := by decide +kernel
private theorem c448 : B 1960008 12 = true := by decide +kernel
private theorem c449 : B 1964104 12 = true := by decide +kernel
private theorem c450 : B 1968200 12 = true := by decide +kernel
private theorem c451 : B 1972296 12 = true := by decide +kernel
private theorem c452 : B 1976392 12 = true := by decide +kernel
private theorem c453 : B 1980488 12 = true := by decide +kernel
private theorem c454 : B 1984584 12 = true := by decide +kernel
private theorem c455 : B 1988680 12 = true := by decide +kernel
private theorem c456 : B 1992776 12 = true := by decide +kernel
private theorem c457 : B 1996872 12 = true := by decide +kernel
private theorem c458 : B 2000968 12 = true := by decide +kernel
private theorem c459 : B 2005064 12 = true := by decide +kernel
private theorem c460 : B 2009160 12 = true := by decide +kernel
private theorem c461 : B 2013256 12 = true := by decide +kernel
private theorem c462 : B 2017352 12 = true := by decide +kernel
private theorem c463 : B 2021448 12 = true := by decide +kernel
private theorem c464 : B 2025544 12 = true := by decide +kernel
private theorem c465 : B 2029640 12 = true := by decide +kernel
private theorem c466 : B 2033736 12 = true := by decide +kernel
private theorem c467 : B 2037832 12 = true := by decide +kernel
private theorem c468 : B 2041928 12 = true := by decide +kernel
private theorem c469 : B 2046024 12 = true := by decide +kernel
private theorem c470 : B 2050120 12 = true := by decide +kernel
private theorem c471 : B 2054216 12 = true := by decide +kernel
private theorem c472 : B 2058312 12 = true := by decide +kernel
private theorem c473 : B 2062408 12 = true := by decide +kernel
private theorem c474 : B 2066504 12 = true := by decide +kernel
private theorem c475 : B 2070600 12 = true := by decide +kernel
private theorem c476 : B 2074696 12 = true := by decide +kernel
private theorem c477 : B 2078792 12 = true := by decide +kernel
private theorem c478 : B 2082888 12 = true := by decide +kernel
private theorem c479 : B 2086984 12 = true := by decide +kernel
private theorem c480 : B 2091080 12 = true := by decide +kernel
private theorem c481 : B 2095176 12 = true := by decide +kernel
private theorem c482 : B 2099272 12 = true := by decide +kernel
private theorem c483 : B 2103368 12 = true := by decide +kernel
private theorem c484 : B 2107464 12 = true := by decide +kernel
private theorem c485 : B 2111560 12 = true := by decide +kernel
private theorem c486 : B 2115656 12 = true := by decide +kernel
private theorem c487 : B 2119752 12 = true := by decide +kernel
private theorem c488 : B 2123848 12 = true := by decide +kernel
private theorem c489 : B 2127944 12 = true := by decide +kernel
private theorem c490 : B 2132040 12 = true := by decide +kernel
private theorem c491 : B 2136136 12 = true := by decide +kernel
private theorem c492 : B 2140232 12 = true := by decide +kernel
private theorem c493 : B 2144328 12 = true := by decide +kernel
private theorem c494 : B 2148424 12 = true := by decide +kernel
private theorem c495 : B 2152520 12 = true := by decide +kernel
private theorem c496 : B 2156616 12 = true := by decide +kernel
private theorem c497 : B 2160712 12 = true := by decide +kernel
private theorem c498 : B 2164808 12 = true := by decide +kernel
private theorem c499 : B 2168904 12 = true := by decide +kernel
private theorem c500 : B 2173000 12 = true := by decide +kernel
private theorem c501 : B 2177096 12 = true := by decide +kernel
private theorem c502 : B 2181192 12 = true := by decide +kernel
private theorem c503 : B 2185288 12 = true := by decide +kernel
private theorem c504 : B 2189384 12 = true := by decide +kernel
private theorem c505 : B 2193480 12 = true := by decide +kernel
private theorem c506 : B 2197576 12 = true := by decide +kernel
private theorem c507 : B 2201672 12 = true := by decide +kernel
private theorem c508 : B 2205768 12 = true := by decide +kernel
private theorem c509 : B 2209864 12 = true := by decide +kernel
private theorem c510 : B 2213960 12 = true := by decide +kernel
private theorem c511 : B 2218056 12 = true := by decide +kernel
private theorem c512 : B 2222152 12 = true := by decide +kernel
private theorem c513 : B 2226248 12 = true := by decide +kernel
private theorem c514 : B 2230344 12 = true := by decide +kernel
private theorem c515 : B 2234440 12 = true := by decide +kernel
private theorem c516 : B 2238536 12 = true := by decide +kernel
private theorem c517 : B 2242632 12 = true := by decide +kernel
private theorem c518 : B 2246728 12 = true := by decide +kernel
private theorem c519 : B 2250824 12 = true := by decide +kernel
private theorem c520 : B 2254920 12 = true := by decide +kernel
private theorem c521 : B 2259016 12 = true := by decide +kernel
private theorem c522 : B 2263112 12 = true := by decide +kernel
private theorem c523 : B 2267208 12 = true := by decide +kernel
private theorem c524 : B 2271304 12 = true := by decide +kernel
private theorem c525 : B 2275400 12 = true := by decide +kernel
private theorem c526 : B 2279496 12 = true := by decide +kernel
private theorem c527 : B 2283592 12 = true := by decide +kernel
private theorem c528 : B 2287688 12 = true := by decide +kernel
private theorem c529 : B 2291784 12 = true := by decide +kernel
private theorem c530 : B 2295880 12 = true := by decide +kernel
private theorem c531 : B 2299976 12 = true := by decide +kernel
private theorem c532 : B 2304072 12 = true := by decide +kernel
private theorem c533 : B 2308168 12 = true := by decide +kernel
private theorem c534 : B 2312264 12 = true := by decide +kernel
private theorem c535 : B 2316360 12 = true := by decide +kernel
private theorem c536 : B 2320456 12 = true := by decide +kernel
private theorem c537 : B 2324552 12 = true := by decide +kernel
private theorem c538 : B 2328648 12 = true := by decide +kernel
private theorem c539 : B 2332744 12 = true := by decide +kernel
private theorem c540 : B 2336840 12 = true := by decide +kernel
private theorem c541 : B 2340936 12 = true := by decide +kernel
private theorem c542 : B 2345032 12 = true := by decide +kernel
private theorem c543 : B 2349128 12 = true := by decide +kernel
private theorem c544 : B 2353224 12 = true := by decide +kernel
private theorem c545 : B 2357320 12 = true := by decide +kernel
private theorem c546 : B 2361416 12 = true := by decide +kernel
private theorem c547 : B 2365512 12 = true := by decide +kernel
private theorem c548 : B 2369608 12 = true := by decide +kernel
private theorem c549 : B 2373704 12 = true := by decide +kernel
private theorem c550 : B 2377800 12 = true := by decide +kernel
private theorem c551 : B 2381896 12 = true := by decide +kernel
private theorem c552 : B 2385992 12 = true := by decide +kernel
private theorem c553 : B 2390088 12 = true := by decide +kernel
private theorem c554 : B 2394184 12 = true := by decide +kernel
private theorem c555 : B 2398280 12 = true := by decide +kernel
private theorem c556 : B 2402376 12 = true := by decide +kernel
private theorem c557 : B 2406472 12 = true := by decide +kernel
private theorem c558 : B 2410568 12 = true := by decide +kernel
private theorem c559 : B 2414664 12 = true := by decide +kernel
private theorem c560 : B 2418760 12 = true := by decide +kernel
private theorem c561 : B 2422856 12 = true := by decide +kernel
private theorem c562 : B 2426952 12 = true := by decide +kernel
private theorem c563 : B 2431048 12 = true := by decide +kernel
private theorem c564 : B 2435144 12 = true := by decide +kernel
private theorem c565 : B 2439240 12 = true := by decide +kernel
private theorem c566 : B 2443336 12 = true := by decide +kernel
private theorem c567 : B 2447432 12 = true := by decide +kernel
private theorem c568 : B 2451528 12 = true := by decide +kernel
private theorem c569 : B 2455624 12 = true := by decide +kernel
private theorem c570 : B 2459720 12 = true := by decide +kernel
private theorem c571 : B 2463816 12 = true := by decide +kernel
private theorem c572 : B 2467912 12 = true := by decide +kernel
private theorem c573 : B 2472008 12 = true := by decide +kernel
private theorem c574 : B 2476104 12 = true := by decide +kernel
private theorem c575 : B 2480200 12 = true := by decide +kernel
private theorem c576 : B 2484296 12 = true := by decide +kernel
private theorem c577 : B 2488392 12 = true := by decide +kernel
private theorem c578 : B 2492488 12 = true := by decide +kernel
private theorem c579 : B 2496584 12 = true := by decide +kernel
private theorem c580 : B 2500680 12 = true := by decide +kernel
private theorem c581 : B 2504776 12 = true := by decide +kernel
private theorem c582 : B 2508872 12 = true := by decide +kernel
private theorem c583 : B 2512968 12 = true := by decide +kernel
private theorem c584 : B 2517064 12 = true := by decide +kernel
private theorem c585 : B 2521160 12 = true := by decide +kernel
private theorem c586 : B 2525256 12 = true := by decide +kernel
private theorem c587 : B 2529352 12 = true := by decide +kernel
private theorem c588 : B 2533448 12 = true := by decide +kernel
private theorem c589 : B 2537544 12 = true := by decide +kernel
private theorem c590 : B 2541640 12 = true := by decide +kernel
private theorem c591 : B 2545736 12 = true := by decide +kernel
private theorem c592 : B 2549832 12 = true := by decide +kernel
private theorem c593 : B 2553928 12 = true := by decide +kernel
private theorem c594 : B 2558024 12 = true := by decide +kernel
private theorem c595 : B 2562120 12 = true := by decide +kernel
private theorem c596 : B 2566216 12 = true := by decide +kernel
private theorem c597 : B 2570312 12 = true := by decide +kernel
private theorem c598 : B 2574408 12 = true := by decide +kernel
private theorem c599 : B 2578504 12 = true := by decide +kernel
private theorem c600 : B 2582600 12 = true := by decide +kernel
private theorem c601 : B 2586696 12 = true := by decide +kernel
private theorem c602 : B 2590792 12 = true := by decide +kernel
private theorem c603 : B 2594888 12 = true := by decide +kernel
private theorem c604 : B 2598984 12 = true := by decide +kernel
private theorem c605 : B 2603080 12 = true := by decide +kernel
private theorem c606 : B 2607176 12 = true := by decide +kernel
private theorem c607 : B 2611272 12 = true := by decide +kernel
private theorem c608 : B 2615368 12 = true := by decide +kernel
private theorem c609 : B 2619464 12 = true := by decide +kernel
private theorem c610 : B 2623560 12 = true := by decide +kernel
private theorem c611 : B 2627656 12 = true := by decide +kernel
private theorem c612 : B 2631752 12 = true := by decide +kernel
private theorem c613 : B 2635848 12 = true := by decide +kernel
private theorem c614 : B 2639944 12 = true := by decide +kernel
private theorem c615 : B 2644040 12 = true := by decide +kernel
private theorem c616 : B 2648136 12 = true := by decide +kernel
private theorem c617 : B 2652232 12 = true := by decide +kernel
private theorem c618 : B 2656328 12 = true := by decide +kernel
private theorem c619 : B 2660424 12 = true := by decide +kernel
private theorem c620 : B 2664520 12 = true := by decide +kernel
private theorem c621 : B 2668616 12 = true := by decide +kernel
private theorem c622 : B 2672712 12 = true := by decide +kernel
private theorem c623 : B 2676808 12 = true := by decide +kernel
private theorem c624 : B 2680904 12 = true := by decide +kernel
private theorem c625 : B 2685000 12 = true := by decide +kernel
private theorem c626 : B 2689096 12 = true := by decide +kernel
private theorem c627 : B 2693192 12 = true := by decide +kernel
private theorem c628 : B 2697288 12 = true := by decide +kernel
private theorem c629 : B 2701384 12 = true := by decide +kernel
private theorem c630 : B 2705480 12 = true := by decide +kernel
private theorem c631 : B 2709576 12 = true := by decide +kernel
private theorem c632 : B 2713672 12 = true := by decide +kernel
private theorem c633 : B 2717768 12 = true := by decide +kernel
private theorem c634 : B 2721864 12 = true := by decide +kernel
private theorem c635 : B 2725960 12 = true := by decide +kernel
private theorem c636 : B 2730056 12 = true := by decide +kernel
private theorem c637 : B 2734152 12 = true := by decide +kernel
private theorem c638 : B 2738248 12 = true := by decide +kernel
private theorem c639 : B 2742344 12 = true := by decide +kernel
private theorem c640 : B 2746440 12 = true := by decide +kernel
private theorem c641 : B 2750536 12 = true := by decide +kernel
private theorem c642 : B 2754632 12 = true := by decide +kernel
private theorem c643 : B 2758728 12 = true := by decide +kernel
private theorem c644 : B 2762824 12 = true := by decide +kernel
private theorem c645 : B 2766920 12 = true := by decide +kernel
private theorem c646 : B 2771016 12 = true := by decide +kernel
private theorem c647 : B 2775112 12 = true := by decide +kernel
private theorem c648 : B 2779208 12 = true := by decide +kernel
private theorem c649 : B 2783304 12 = true := by decide +kernel
private theorem c650 : B 2787400 12 = true := by decide +kernel
private theorem c651 : B 2791496 12 = true := by decide +kernel
private theorem c652 : B 2795592 12 = true := by decide +kernel
private theorem c653 : B 2799688 12 = true := by decide +kernel
private theorem c654 : B 2803784 12 = true := by decide +kernel
private theorem c655 : B 2807880 12 = true := by decide +kernel
private theorem c656 : B 2811976 12 = true := by decide +kernel
private theorem c657 : B 2816072 12 = true := by decide +kernel
private theorem c658 : B 2820168 12 = true := by decide +kernel
private theorem c659 : B 2824264 12 = true := by decide +kernel
private theorem c660 : B 2828360 12 = true := by decide +kernel
private theorem c661 : B 2832456 12 = true := by decide +kernel
private theorem c662 : B 2836552 12 = true := by decide +kernel
private theorem c663 : B 2840648 12 = true := by decide +kernel
private theorem c664 : B 2844744 12 = true := by decide +kernel
private theorem c665 : B 2848840 12 = true := by decide +kernel
private theorem c666 : B 2852936 12 = true := by decide +kernel
private theorem c667 : B 2857032 12 = true := by decide +kernel
private theorem c668 : B 2861128 12 = true := by decide +kernel
private theorem c669 : B 2865224 12 = true := by decide +kernel
private theorem c670 : B 2869320 12 = true := by decide +kernel
private theorem c671 : B 2873416 12 = true := by decide +kernel
private theorem c672 : B 2877512 12 = true := by decide +kernel
private theorem c673 : B 2881608 12 = true := by decide +kernel
private theorem c674 : B 2885704 12 = true := by decide +kernel
private theorem c675 : B 2889800 12 = true := by decide +kernel
private theorem c676 : B 2893896 12 = true := by decide +kernel
private theorem c677 : B 2897992 12 = true := by decide +kernel
private theorem c678 : B 2902088 12 = true := by decide +kernel
private theorem c679 : B 2906184 12 = true := by decide +kernel
private theorem c680 : B 2910280 12 = true := by decide +kernel
private theorem c681 : B 2914376 12 = true := by decide +kernel
private theorem c682 : B 2918472 12 = true := by decide +kernel
private theorem c683 : B 2922568 12 = true := by decide +kernel
private theorem c684 : B 2926664 12 = true := by decide +kernel
private theorem c685 : B 2930760 12 = true := by decide +kernel
private theorem c686 : B 2934856 12 = true := by decide +kernel
private theorem c687 : B 2938952 12 = true := by decide +kernel
private theorem c688 : B 2943048 12 = true := by decide +kernel
private theorem c689 : B 2947144 12 = true := by decide +kernel
private theorem c690 : B 2951240 12 = true := by decide +kernel
private theorem c691 : B 2955336 12 = true := by decide +kernel
private theorem c692 : B 2959432 12 = true := by decide +kernel
private theorem c693 : B 2963528 12 = true := by decide +kernel
private theorem c694 : B 2967624 12 = true := by decide +kernel
private theorem c695 : B 2971720 12 = true := by decide +kernel
private theorem c696 : B 2975816 12 = true := by decide +kernel
private theorem c697 : B 2979912 12 = true := by decide +kernel
private theorem c698 : B 2984008 12 = true := by decide +kernel
private theorem c699 : B 2988104 12 = true := by decide +kernel
private theorem c700 : B 2992200 12 = true := by decide +kernel
private theorem c701 : B 2996296 12 = true := by decide +kernel
private theorem c702 : B 3000392 12 = true := by decide +kernel
private theorem c703 : B 3004488 12 = true := by decide +kernel
private theorem c704 : B 3008584 12 = true := by decide +kernel
private theorem c705 : B 3012680 12 = true := by decide +kernel
private theorem c706 : B 3016776 12 = true := by decide +kernel
private theorem c707 : B 3020872 12 = true := by decide +kernel
private theorem c708 : B 3024968 12 = true := by decide +kernel
private theorem c709 : B 3029064 12 = true := by decide +kernel
private theorem c710 : B 3033160 12 = true := by decide +kernel
private theorem c711 : B 3037256 12 = true := by decide +kernel
private theorem c712 : B 3041352 12 = true := by decide +kernel
private theorem c713 : B 3045448 12 = true := by decide +kernel
private theorem c714 : B 3049544 12 = true := by decide +kernel
private theorem c715 : B 3053640 12 = true := by decide +kernel
private theorem c716 : B 3057736 12 = true := by decide +kernel
private theorem c717 : B 3061832 12 = true := by decide +kernel
private theorem c718 : B 3065928 12 = true := by decide +kernel
private theorem c719 : B 3070024 12 = true := by decide +kernel
private theorem c720 : B 3074120 12 = true := by decide +kernel
private theorem c721 : B 3078216 12 = true := by decide +kernel
private theorem c722 : B 3082312 12 = true := by decide +kernel
private theorem c723 : B 3086408 12 = true := by decide +kernel
private theorem c724 : B 3090504 12 = true := by decide +kernel
private theorem c725 : B 3094600 12 = true := by decide +kernel
private theorem c726 : B 3098696 12 = true := by decide +kernel
private theorem c727 : B 3102792 12 = true := by decide +kernel
private theorem c728 : B 3106888 12 = true := by decide +kernel
private theorem c729 : B 3110984 12 = true := by decide +kernel
private theorem c730 : B 3115080 12 = true := by decide +kernel
private theorem c731 : B 3119176 12 = true := by decide +kernel
private theorem c732 : B 3123272 12 = true := by decide +kernel
private theorem c733 : B 3127368 12 = true := by decide +kernel
private theorem c734 : B 3131464 12 = true := by decide +kernel
private theorem c735 : B 3135560 12 = true := by decide +kernel
private theorem c736 : B 3139656 12 = true := by decide +kernel
private theorem c737 : B 3143752 12 = true := by decide +kernel
private theorem c738 : B 3147848 12 = true := by decide +kernel
private theorem c739 : B 3151944 12 = true := by decide +kernel
private theorem c740 : B 3156040 12 = true := by decide +kernel
private theorem c741 : B 3160136 12 = true := by decide +kernel
private theorem c742 : B 3164232 12 = true := by decide +kernel
private theorem c743 : B 3168328 12 = true := by decide +kernel
private theorem c744 : B 3172424 12 = true := by decide +kernel
private theorem c745 : B 3176520 12 = true := by decide +kernel
private theorem c746 : B 3180616 12 = true := by decide +kernel
private theorem c747 : B 3184712 12 = true := by decide +kernel
private theorem c748 : B 3188808 12 = true := by decide +kernel
private theorem c749 : B 3192904 12 = true := by decide +kernel
private theorem c750 : B 3197000 12 = true := by decide +kernel
private theorem c751 : B 3201096 12 = true := by decide +kernel
private theorem c752 : B 3205192 12 = true := by decide +kernel
private theorem c753 : B 3209288 12 = true := by decide +kernel
private theorem c754 : B 3213384 12 = true := by decide +kernel
private theorem c755 : B 3217480 12 = true := by decide +kernel
private theorem c756 : B 3221576 12 = true := by decide +kernel
private theorem c757 : B 3225672 12 = true := by decide +kernel
private theorem c758 : B 3229768 12 = true := by decide +kernel
private theorem c759 : B 3233864 12 = true := by decide +kernel
private theorem c760 : B 3237960 12 = true := by decide +kernel
private theorem c761 : B 3242056 12 = true := by decide +kernel
private theorem c762 : B 3246152 12 = true := by decide +kernel
private theorem c763 : B 3250248 12 = true := by decide +kernel
private theorem c764 : B 3254344 12 = true := by decide +kernel
private theorem c765 : B 3258440 12 = true := by decide +kernel
private theorem c766 : B 3262536 12 = true := by decide +kernel
private theorem c767 : B 3266632 12 = true := by decide +kernel
private theorem c768 : B 3270728 12 = true := by decide +kernel
private theorem c769 : B 3274824 12 = true := by decide +kernel
private theorem c770 : B 3278920 12 = true := by decide +kernel
private theorem c771 : B 3283016 12 = true := by decide +kernel
private theorem c772 : B 3287112 12 = true := by decide +kernel
private theorem c773 : B 3291208 12 = true := by decide +kernel
private theorem c774 : B 3295304 12 = true := by decide +kernel
private theorem c775 : B 3299400 12 = true := by decide +kernel
private theorem c776 : B 3303496 12 = true := by decide +kernel
private theorem c777 : B 3307592 12 = true := by decide +kernel
private theorem c778 : B 3311688 12 = true := by decide +kernel
private theorem c779 : B 3315784 12 = true := by decide +kernel
private theorem c780 : B 3319880 12 = true := by decide +kernel
private theorem c781 : B 3323976 12 = true := by decide +kernel
private theorem c782 : B 3328072 12 = true := by decide +kernel
private theorem c783 : B 3332168 12 = true := by decide +kernel
private theorem c784 : B 3336264 12 = true := by decide +kernel
private theorem c785 : B 3340360 12 = true := by decide +kernel
private theorem c786 : B 3344456 12 = true := by decide +kernel
private theorem c787 : B 3348552 12 = true := by decide +kernel
private theorem c788 : B 3352648 12 = true := by decide +kernel
private theorem c789 : B 3356744 12 = true := by decide +kernel
private theorem c790 : B 3360840 12 = true := by decide +kernel
private theorem c791 : B 3364936 12 = true := by decide +kernel
private theorem c792 : B 3369032 12 = true := by decide +kernel
private theorem c793 : B 3373128 12 = true := by decide +kernel
private theorem c794 : B 3377224 12 = true := by decide +kernel
private theorem c795 : B 3381320 12 = true := by decide +kernel
private theorem c796 : B 3385416 12 = true := by decide +kernel
private theorem c797 : B 3389512 12 = true := by decide +kernel
private theorem c798 : B 3393608 12 = true := by decide +kernel
private theorem c799 : B 3397704 12 = true := by decide +kernel
private theorem c800 : B 3401800 12 = true := by decide +kernel
private theorem c801 : B 3405896 12 = true := by decide +kernel
private theorem c802 : B 3409992 12 = true := by decide +kernel
private theorem c803 : B 3414088 12 = true := by decide +kernel
private theorem c804 : B 3418184 12 = true := by decide +kernel
private theorem c805 : B 3422280 12 = true := by decide +kernel
private theorem c806 : B 3426376 12 = true := by decide +kernel
private theorem c807 : B 3430472 12 = true := by decide +kernel
private theorem c808 : B 3434568 12 = true := by decide +kernel
private theorem c809 : B 3438664 12 = true := by decide +kernel
private theorem c810 : B 3442760 12 = true := by decide +kernel
private theorem c811 : B 3446856 12 = true := by decide +kernel
private theorem c812 : B 3450952 12 = true := by decide +kernel
private theorem c813 : B 3455048 12 = true := by decide +kernel
private theorem c814 : B 3459144 12 = true := by decide +kernel
private theorem c815 : B 3463240 12 = true := by decide +kernel
private theorem c816 : B 3467336 12 = true := by decide +kernel
private theorem c817 : B 3471432 12 = true := by decide +kernel
private theorem c818 : B 3475528 12 = true := by decide +kernel
private theorem c819 : B 3479624 12 = true := by decide +kernel
private theorem c820 : B 3483720 12 = true := by decide +kernel
private theorem c821 : B 3487816 12 = true := by decide +kernel
private theorem c822 : B 3491912 12 = true := by decide +kernel
private theorem c823 : B 3496008 12 = true := by decide +kernel
private theorem c824 : B 3500104 12 = true := by decide +kernel
private theorem c825 : B 3504200 12 = true := by decide +kernel
private theorem c826 : B 3508296 12 = true := by decide +kernel
private theorem c827 : B 3512392 12 = true := by decide +kernel
private theorem c828 : B 3516488 12 = true := by decide +kernel
private theorem c829 : B 3520584 12 = true := by decide +kernel
private theorem c830 : B 3524680 12 = true := by decide +kernel
private theorem c831 : B 3528776 12 = true := by decide +kernel
private theorem c832 : B 3532872 12 = true := by decide +kernel
private theorem c833 : B 3536968 12 = true := by decide +kernel
private theorem c834 : B 3541064 12 = true := by decide +kernel
private theorem c835 : B 3545160 12 = true := by decide +kernel
private theorem c836 : B 3549256 12 = true := by decide +kernel
private theorem c837 : B 3553352 12 = true := by decide +kernel
private theorem c838 : B 3557448 12 = true := by decide +kernel
private theorem c839 : B 3561544 12 = true := by decide +kernel
private theorem c840 : B 3565640 12 = true := by decide +kernel
private theorem c841 : B 3569736 12 = true := by decide +kernel
private theorem c842 : B 3573832 12 = true := by decide +kernel
private theorem c843 : B 3577928 12 = true := by decide +kernel
private theorem c844 : B 3582024 12 = true := by decide +kernel
private theorem c845 : B 3586120 12 = true := by decide +kernel
private theorem c846 : B 3590216 12 = true := by decide +kernel
private theorem c847 : B 3594312 12 = true := by decide +kernel
private theorem c848 : B 3598408 12 = true := by decide +kernel
private theorem c849 : B 3602504 12 = true := by decide +kernel
private theorem c850 : B 3606600 12 = true := by decide +kernel
private theorem c851 : B 3610696 12 = true := by decide +kernel
private theorem c852 : B 3614792 12 = true := by decide +kernel
private theorem c853 : B 3618888 12 = true := by decide +kernel
private theorem c854 : B 3622984 12 = true := by decide +kernel
private theorem c855 : B 3627080 12 = true := by decide +kernel
private theorem c856 : B 3631176 12 = true := by decide +kernel
private theorem c857 : B 3635272 12 = true := by decide +kernel
private theorem c858 : B 3639368 12 = true := by decide +kernel
private theorem c859 : B 3643464 12 = true := by decide +kernel
private theorem c860 : B 3647560 12 = true := by decide +kernel
private theorem c861 : B 3651656 12 = true := by decide +kernel
private theorem c862 : B 3655752 12 = true := by decide +kernel
private theorem c863 : B 3659848 12 = true := by decide +kernel
private theorem c864 : B 3663944 12 = true := by decide +kernel
private theorem c865 : B 3668040 12 = true := by decide +kernel
private theorem c866 : B 3672136 12 = true := by decide +kernel
private theorem c867 : B 3676232 12 = true := by decide +kernel
private theorem c868 : B 3680328 12 = true := by decide +kernel
private theorem c869 : B 3684424 12 = true := by decide +kernel
private theorem c870 : B 3688520 12 = true := by decide +kernel
private theorem c871 : B 3692616 12 = true := by decide +kernel
private theorem c872 : B 3696712 12 = true := by decide +kernel
private theorem c873 : B 3700808 12 = true := by decide +kernel
private theorem c874 : B 3704904 12 = true := by decide +kernel
private theorem c875 : B 3709000 12 = true := by decide +kernel
private theorem c876 : B 3713096 12 = true := by decide +kernel
private theorem c877 : B 3717192 12 = true := by decide +kernel
private theorem c878 : B 3721288 12 = true := by decide +kernel
private theorem c879 : B 3725384 12 = true := by decide +kernel
private theorem c880 : B 3729480 12 = true := by decide +kernel
private theorem c881 : B 3733576 12 = true := by decide +kernel
private theorem c882 : B 3737672 12 = true := by decide +kernel
private theorem c883 : B 3741768 12 = true := by decide +kernel
private theorem c884 : B 3745864 12 = true := by decide +kernel
private theorem c885 : B 3749960 12 = true := by decide +kernel
private theorem c886 : B 3754056 12 = true := by decide +kernel
private theorem c887 : B 3758152 12 = true := by decide +kernel
private theorem c888 : B 3762248 12 = true := by decide +kernel
private theorem c889 : B 3766344 12 = true := by decide +kernel
private theorem c890 : B 3770440 12 = true := by decide +kernel
private theorem c891 : B 3774536 12 = true := by decide +kernel
private theorem c892 : B 3778632 12 = true := by decide +kernel
private theorem c893 : B 3782728 12 = true := by decide +kernel
private theorem c894 : B 3786824 12 = true := by decide +kernel
private theorem c895 : B 3790920 12 = true := by decide +kernel
private theorem c896 : B 3795016 12 = true := by decide +kernel
private theorem c897 : B 3799112 12 = true := by decide +kernel
private theorem c898 : B 3803208 12 = true := by decide +kernel
private theorem c899 : B 3807304 12 = true := by decide +kernel
private theorem c900 : B 3811400 12 = true := by decide +kernel
private theorem c901 : B 3815496 12 = true := by decide +kernel
private theorem c902 : B 3819592 12 = true := by decide +kernel
private theorem c903 : B 3823688 12 = true := by decide +kernel
private theorem c904 : B 3827784 12 = true := by decide +kernel
private theorem c905 : B 3831880 12 = true := by decide +kernel
private theorem c906 : B 3835976 12 = true := by decide +kernel
private theorem c907 : B 3840072 12 = true := by decide +kernel
private theorem c908 : B 3844168 12 = true := by decide +kernel
private theorem c909 : B 3848264 12 = true := by decide +kernel
private theorem c910 : B 3852360 12 = true := by decide +kernel
private theorem c911 : B 3856456 12 = true := by decide +kernel
private theorem c912 : B 3860552 12 = true := by decide +kernel
private theorem c913 : B 3864648 12 = true := by decide +kernel
private theorem c914 : B 3868744 12 = true := by decide +kernel
private theorem c915 : B 3872840 12 = true := by decide +kernel
private theorem c916 : B 3876936 12 = true := by decide +kernel
private theorem c917 : B 3881032 12 = true := by decide +kernel
private theorem c918 : B 3885128 12 = true := by decide +kernel
private theorem c919 : B 3889224 12 = true := by decide +kernel
private theorem c920 : B 3893320 12 = true := by decide +kernel
private theorem c921 : B 3897416 12 = true := by decide +kernel
private theorem c922 : B 3901512 12 = true := by decide +kernel
private theorem c923 : B 3905608 12 = true := by decide +kernel
private theorem c924 : B 3909704 12 = true := by decide +kernel
private theorem c925 : B 3913800 12 = true := by decide +kernel
private theorem c926 : B 3917896 12 = true := by decide +kernel
private theorem c927 : B 3921992 12 = true := by decide +kernel
private theorem c928 : B 3926088 12 = true := by decide +kernel
private theorem c929 : B 3930184 12 = true := by decide +kernel

private theorem r0 : R 125000 129096 := seg c0
private theorem r1 : R 125000 133192 := joinSeg r0 (seg c1)
private theorem r2 : R 125000 137288 := joinSeg r1 (seg c2)
private theorem r3 : R 125000 141384 := joinSeg r2 (seg c3)
private theorem r4 : R 125000 145480 := joinSeg r3 (seg c4)
private theorem r5 : R 125000 149576 := joinSeg r4 (seg c5)
private theorem r6 : R 125000 153672 := joinSeg r5 (seg c6)
private theorem r7 : R 125000 157768 := joinSeg r6 (seg c7)
private theorem r8 : R 125000 161864 := joinSeg r7 (seg c8)
private theorem r9 : R 125000 165960 := joinSeg r8 (seg c9)
private theorem r10 : R 125000 170056 := joinSeg r9 (seg c10)
private theorem r11 : R 125000 174152 := joinSeg r10 (seg c11)
private theorem r12 : R 125000 178248 := joinSeg r11 (seg c12)
private theorem r13 : R 125000 182344 := joinSeg r12 (seg c13)
private theorem r14 : R 125000 186440 := joinSeg r13 (seg c14)
private theorem r15 : R 125000 190536 := joinSeg r14 (seg c15)
private theorem r16 : R 125000 194632 := joinSeg r15 (seg c16)
private theorem r17 : R 125000 198728 := joinSeg r16 (seg c17)
private theorem r18 : R 125000 202824 := joinSeg r17 (seg c18)
private theorem r19 : R 125000 206920 := joinSeg r18 (seg c19)
private theorem r20 : R 125000 211016 := joinSeg r19 (seg c20)
private theorem r21 : R 125000 215112 := joinSeg r20 (seg c21)
private theorem r22 : R 125000 219208 := joinSeg r21 (seg c22)
private theorem r23 : R 125000 223304 := joinSeg r22 (seg c23)
private theorem r24 : R 125000 227400 := joinSeg r23 (seg c24)
private theorem r25 : R 125000 231496 := joinSeg r24 (seg c25)
private theorem r26 : R 125000 235592 := joinSeg r25 (seg c26)
private theorem r27 : R 125000 239688 := joinSeg r26 (seg c27)
private theorem r28 : R 125000 243784 := joinSeg r27 (seg c28)
private theorem r29 : R 125000 247880 := joinSeg r28 (seg c29)
private theorem r30 : R 125000 251976 := joinSeg r29 (seg c30)
private theorem r31 : R 125000 256072 := joinSeg r30 (seg c31)
private theorem r32 : R 125000 260168 := joinSeg r31 (seg c32)
private theorem r33 : R 125000 264264 := joinSeg r32 (seg c33)
private theorem r34 : R 125000 268360 := joinSeg r33 (seg c34)
private theorem r35 : R 125000 272456 := joinSeg r34 (seg c35)
private theorem r36 : R 125000 276552 := joinSeg r35 (seg c36)
private theorem r37 : R 125000 280648 := joinSeg r36 (seg c37)
private theorem r38 : R 125000 284744 := joinSeg r37 (seg c38)
private theorem r39 : R 125000 288840 := joinSeg r38 (seg c39)
private theorem r40 : R 125000 292936 := joinSeg r39 (seg c40)
private theorem r41 : R 125000 297032 := joinSeg r40 (seg c41)
private theorem r42 : R 125000 301128 := joinSeg r41 (seg c42)
private theorem r43 : R 125000 305224 := joinSeg r42 (seg c43)
private theorem r44 : R 125000 309320 := joinSeg r43 (seg c44)
private theorem r45 : R 125000 313416 := joinSeg r44 (seg c45)
private theorem r46 : R 125000 317512 := joinSeg r45 (seg c46)
private theorem r47 : R 125000 321608 := joinSeg r46 (seg c47)
private theorem r48 : R 125000 325704 := joinSeg r47 (seg c48)
private theorem r49 : R 125000 329800 := joinSeg r48 (seg c49)
private theorem r50 : R 125000 333896 := joinSeg r49 (seg c50)
private theorem r51 : R 125000 337992 := joinSeg r50 (seg c51)
private theorem r52 : R 125000 342088 := joinSeg r51 (seg c52)
private theorem r53 : R 125000 346184 := joinSeg r52 (seg c53)
private theorem r54 : R 125000 350280 := joinSeg r53 (seg c54)
private theorem r55 : R 125000 354376 := joinSeg r54 (seg c55)
private theorem r56 : R 125000 358472 := joinSeg r55 (seg c56)
private theorem r57 : R 125000 362568 := joinSeg r56 (seg c57)
private theorem r58 : R 125000 366664 := joinSeg r57 (seg c58)
private theorem r59 : R 125000 370760 := joinSeg r58 (seg c59)
private theorem r60 : R 125000 374856 := joinSeg r59 (seg c60)
private theorem r61 : R 125000 378952 := joinSeg r60 (seg c61)
private theorem r62 : R 125000 383048 := joinSeg r61 (seg c62)
private theorem r63 : R 125000 387144 := joinSeg r62 (seg c63)
private theorem r64 : R 125000 391240 := joinSeg r63 (seg c64)
private theorem r65 : R 125000 395336 := joinSeg r64 (seg c65)
private theorem r66 : R 125000 399432 := joinSeg r65 (seg c66)
private theorem r67 : R 125000 403528 := joinSeg r66 (seg c67)
private theorem r68 : R 125000 407624 := joinSeg r67 (seg c68)
private theorem r69 : R 125000 411720 := joinSeg r68 (seg c69)
private theorem r70 : R 125000 415816 := joinSeg r69 (seg c70)
private theorem r71 : R 125000 419912 := joinSeg r70 (seg c71)
private theorem r72 : R 125000 424008 := joinSeg r71 (seg c72)
private theorem r73 : R 125000 428104 := joinSeg r72 (seg c73)
private theorem r74 : R 125000 432200 := joinSeg r73 (seg c74)
private theorem r75 : R 125000 436296 := joinSeg r74 (seg c75)
private theorem r76 : R 125000 440392 := joinSeg r75 (seg c76)
private theorem r77 : R 125000 444488 := joinSeg r76 (seg c77)
private theorem r78 : R 125000 448584 := joinSeg r77 (seg c78)
private theorem r79 : R 125000 452680 := joinSeg r78 (seg c79)
private theorem r80 : R 125000 456776 := joinSeg r79 (seg c80)
private theorem r81 : R 125000 460872 := joinSeg r80 (seg c81)
private theorem r82 : R 125000 464968 := joinSeg r81 (seg c82)
private theorem r83 : R 125000 469064 := joinSeg r82 (seg c83)
private theorem r84 : R 125000 473160 := joinSeg r83 (seg c84)
private theorem r85 : R 125000 477256 := joinSeg r84 (seg c85)
private theorem r86 : R 125000 481352 := joinSeg r85 (seg c86)
private theorem r87 : R 125000 485448 := joinSeg r86 (seg c87)
private theorem r88 : R 125000 489544 := joinSeg r87 (seg c88)
private theorem r89 : R 125000 493640 := joinSeg r88 (seg c89)
private theorem r90 : R 125000 497736 := joinSeg r89 (seg c90)
private theorem r91 : R 125000 501832 := joinSeg r90 (seg c91)
private theorem r92 : R 125000 505928 := joinSeg r91 (seg c92)
private theorem r93 : R 125000 510024 := joinSeg r92 (seg c93)
private theorem r94 : R 125000 514120 := joinSeg r93 (seg c94)
private theorem r95 : R 125000 518216 := joinSeg r94 (seg c95)
private theorem r96 : R 125000 522312 := joinSeg r95 (seg c96)
private theorem r97 : R 125000 526408 := joinSeg r96 (seg c97)
private theorem r98 : R 125000 530504 := joinSeg r97 (seg c98)
private theorem r99 : R 125000 534600 := joinSeg r98 (seg c99)
private theorem r100 : R 125000 538696 := joinSeg r99 (seg c100)
private theorem r101 : R 125000 542792 := joinSeg r100 (seg c101)
private theorem r102 : R 125000 546888 := joinSeg r101 (seg c102)
private theorem r103 : R 125000 550984 := joinSeg r102 (seg c103)
private theorem r104 : R 125000 555080 := joinSeg r103 (seg c104)
private theorem r105 : R 125000 559176 := joinSeg r104 (seg c105)
private theorem r106 : R 125000 563272 := joinSeg r105 (seg c106)
private theorem r107 : R 125000 567368 := joinSeg r106 (seg c107)
private theorem r108 : R 125000 571464 := joinSeg r107 (seg c108)
private theorem r109 : R 125000 575560 := joinSeg r108 (seg c109)
private theorem r110 : R 125000 579656 := joinSeg r109 (seg c110)
private theorem r111 : R 125000 583752 := joinSeg r110 (seg c111)
private theorem r112 : R 125000 587848 := joinSeg r111 (seg c112)
private theorem r113 : R 125000 591944 := joinSeg r112 (seg c113)
private theorem r114 : R 125000 596040 := joinSeg r113 (seg c114)
private theorem r115 : R 125000 600136 := joinSeg r114 (seg c115)
private theorem r116 : R 125000 604232 := joinSeg r115 (seg c116)
private theorem r117 : R 125000 608328 := joinSeg r116 (seg c117)
private theorem r118 : R 125000 612424 := joinSeg r117 (seg c118)
private theorem r119 : R 125000 616520 := joinSeg r118 (seg c119)
private theorem r120 : R 125000 620616 := joinSeg r119 (seg c120)
private theorem r121 : R 125000 624712 := joinSeg r120 (seg c121)
private theorem r122 : R 125000 628808 := joinSeg r121 (seg c122)
private theorem r123 : R 125000 632904 := joinSeg r122 (seg c123)
private theorem r124 : R 125000 637000 := joinSeg r123 (seg c124)
private theorem r125 : R 125000 641096 := joinSeg r124 (seg c125)
private theorem r126 : R 125000 645192 := joinSeg r125 (seg c126)
private theorem r127 : R 125000 649288 := joinSeg r126 (seg c127)
private theorem r128 : R 125000 653384 := joinSeg r127 (seg c128)
private theorem r129 : R 125000 657480 := joinSeg r128 (seg c129)
private theorem r130 : R 125000 661576 := joinSeg r129 (seg c130)
private theorem r131 : R 125000 665672 := joinSeg r130 (seg c131)
private theorem r132 : R 125000 669768 := joinSeg r131 (seg c132)
private theorem r133 : R 125000 673864 := joinSeg r132 (seg c133)
private theorem r134 : R 125000 677960 := joinSeg r133 (seg c134)
private theorem r135 : R 125000 682056 := joinSeg r134 (seg c135)
private theorem r136 : R 125000 686152 := joinSeg r135 (seg c136)
private theorem r137 : R 125000 690248 := joinSeg r136 (seg c137)
private theorem r138 : R 125000 694344 := joinSeg r137 (seg c138)
private theorem r139 : R 125000 698440 := joinSeg r138 (seg c139)
private theorem r140 : R 125000 702536 := joinSeg r139 (seg c140)
private theorem r141 : R 125000 706632 := joinSeg r140 (seg c141)
private theorem r142 : R 125000 710728 := joinSeg r141 (seg c142)
private theorem r143 : R 125000 714824 := joinSeg r142 (seg c143)
private theorem r144 : R 125000 718920 := joinSeg r143 (seg c144)
private theorem r145 : R 125000 723016 := joinSeg r144 (seg c145)
private theorem r146 : R 125000 727112 := joinSeg r145 (seg c146)
private theorem r147 : R 125000 731208 := joinSeg r146 (seg c147)
private theorem r148 : R 125000 735304 := joinSeg r147 (seg c148)
private theorem r149 : R 125000 739400 := joinSeg r148 (seg c149)
private theorem r150 : R 125000 743496 := joinSeg r149 (seg c150)
private theorem r151 : R 125000 747592 := joinSeg r150 (seg c151)
private theorem r152 : R 125000 751688 := joinSeg r151 (seg c152)
private theorem r153 : R 125000 755784 := joinSeg r152 (seg c153)
private theorem r154 : R 125000 759880 := joinSeg r153 (seg c154)
private theorem r155 : R 125000 763976 := joinSeg r154 (seg c155)
private theorem r156 : R 125000 768072 := joinSeg r155 (seg c156)
private theorem r157 : R 125000 772168 := joinSeg r156 (seg c157)
private theorem r158 : R 125000 776264 := joinSeg r157 (seg c158)
private theorem r159 : R 125000 780360 := joinSeg r158 (seg c159)
private theorem r160 : R 125000 784456 := joinSeg r159 (seg c160)
private theorem r161 : R 125000 788552 := joinSeg r160 (seg c161)
private theorem r162 : R 125000 792648 := joinSeg r161 (seg c162)
private theorem r163 : R 125000 796744 := joinSeg r162 (seg c163)
private theorem r164 : R 125000 800840 := joinSeg r163 (seg c164)
private theorem r165 : R 125000 804936 := joinSeg r164 (seg c165)
private theorem r166 : R 125000 809032 := joinSeg r165 (seg c166)
private theorem r167 : R 125000 813128 := joinSeg r166 (seg c167)
private theorem r168 : R 125000 817224 := joinSeg r167 (seg c168)
private theorem r169 : R 125000 821320 := joinSeg r168 (seg c169)
private theorem r170 : R 125000 825416 := joinSeg r169 (seg c170)
private theorem r171 : R 125000 829512 := joinSeg r170 (seg c171)
private theorem r172 : R 125000 833608 := joinSeg r171 (seg c172)
private theorem r173 : R 125000 837704 := joinSeg r172 (seg c173)
private theorem r174 : R 125000 841800 := joinSeg r173 (seg c174)
private theorem r175 : R 125000 845896 := joinSeg r174 (seg c175)
private theorem r176 : R 125000 849992 := joinSeg r175 (seg c176)
private theorem r177 : R 125000 854088 := joinSeg r176 (seg c177)
private theorem r178 : R 125000 858184 := joinSeg r177 (seg c178)
private theorem r179 : R 125000 862280 := joinSeg r178 (seg c179)
private theorem r180 : R 125000 866376 := joinSeg r179 (seg c180)
private theorem r181 : R 125000 870472 := joinSeg r180 (seg c181)
private theorem r182 : R 125000 874568 := joinSeg r181 (seg c182)
private theorem r183 : R 125000 878664 := joinSeg r182 (seg c183)
private theorem r184 : R 125000 882760 := joinSeg r183 (seg c184)
private theorem r185 : R 125000 886856 := joinSeg r184 (seg c185)
private theorem r186 : R 125000 890952 := joinSeg r185 (seg c186)
private theorem r187 : R 125000 895048 := joinSeg r186 (seg c187)
private theorem r188 : R 125000 899144 := joinSeg r187 (seg c188)
private theorem r189 : R 125000 903240 := joinSeg r188 (seg c189)
private theorem r190 : R 125000 907336 := joinSeg r189 (seg c190)
private theorem r191 : R 125000 911432 := joinSeg r190 (seg c191)
private theorem r192 : R 125000 915528 := joinSeg r191 (seg c192)
private theorem r193 : R 125000 919624 := joinSeg r192 (seg c193)
private theorem r194 : R 125000 923720 := joinSeg r193 (seg c194)
private theorem r195 : R 125000 927816 := joinSeg r194 (seg c195)
private theorem r196 : R 125000 931912 := joinSeg r195 (seg c196)
private theorem r197 : R 125000 936008 := joinSeg r196 (seg c197)
private theorem r198 : R 125000 940104 := joinSeg r197 (seg c198)
private theorem r199 : R 125000 944200 := joinSeg r198 (seg c199)
private theorem r200 : R 125000 948296 := joinSeg r199 (seg c200)
private theorem r201 : R 125000 952392 := joinSeg r200 (seg c201)
private theorem r202 : R 125000 956488 := joinSeg r201 (seg c202)
private theorem r203 : R 125000 960584 := joinSeg r202 (seg c203)
private theorem r204 : R 125000 964680 := joinSeg r203 (seg c204)
private theorem r205 : R 125000 968776 := joinSeg r204 (seg c205)
private theorem r206 : R 125000 972872 := joinSeg r205 (seg c206)
private theorem r207 : R 125000 976968 := joinSeg r206 (seg c207)
private theorem r208 : R 125000 981064 := joinSeg r207 (seg c208)
private theorem r209 : R 125000 985160 := joinSeg r208 (seg c209)
private theorem r210 : R 125000 989256 := joinSeg r209 (seg c210)
private theorem r211 : R 125000 993352 := joinSeg r210 (seg c211)
private theorem r212 : R 125000 997448 := joinSeg r211 (seg c212)
private theorem r213 : R 125000 1001544 := joinSeg r212 (seg c213)
private theorem r214 : R 125000 1005640 := joinSeg r213 (seg c214)
private theorem r215 : R 125000 1009736 := joinSeg r214 (seg c215)
private theorem r216 : R 125000 1013832 := joinSeg r215 (seg c216)
private theorem r217 : R 125000 1017928 := joinSeg r216 (seg c217)
private theorem r218 : R 125000 1022024 := joinSeg r217 (seg c218)
private theorem r219 : R 125000 1026120 := joinSeg r218 (seg c219)
private theorem r220 : R 125000 1030216 := joinSeg r219 (seg c220)
private theorem r221 : R 125000 1034312 := joinSeg r220 (seg c221)
private theorem r222 : R 125000 1038408 := joinSeg r221 (seg c222)
private theorem r223 : R 125000 1042504 := joinSeg r222 (seg c223)
private theorem r224 : R 125000 1046600 := joinSeg r223 (seg c224)
private theorem r225 : R 125000 1050696 := joinSeg r224 (seg c225)
private theorem r226 : R 125000 1054792 := joinSeg r225 (seg c226)
private theorem r227 : R 125000 1058888 := joinSeg r226 (seg c227)
private theorem r228 : R 125000 1062984 := joinSeg r227 (seg c228)
private theorem r229 : R 125000 1067080 := joinSeg r228 (seg c229)
private theorem r230 : R 125000 1071176 := joinSeg r229 (seg c230)
private theorem r231 : R 125000 1075272 := joinSeg r230 (seg c231)
private theorem r232 : R 125000 1079368 := joinSeg r231 (seg c232)
private theorem r233 : R 125000 1083464 := joinSeg r232 (seg c233)
private theorem r234 : R 125000 1087560 := joinSeg r233 (seg c234)
private theorem r235 : R 125000 1091656 := joinSeg r234 (seg c235)
private theorem r236 : R 125000 1095752 := joinSeg r235 (seg c236)
private theorem r237 : R 125000 1099848 := joinSeg r236 (seg c237)
private theorem r238 : R 125000 1103944 := joinSeg r237 (seg c238)
private theorem r239 : R 125000 1108040 := joinSeg r238 (seg c239)
private theorem r240 : R 125000 1112136 := joinSeg r239 (seg c240)
private theorem r241 : R 125000 1116232 := joinSeg r240 (seg c241)
private theorem r242 : R 125000 1120328 := joinSeg r241 (seg c242)
private theorem r243 : R 125000 1124424 := joinSeg r242 (seg c243)
private theorem r244 : R 125000 1128520 := joinSeg r243 (seg c244)
private theorem r245 : R 125000 1132616 := joinSeg r244 (seg c245)
private theorem r246 : R 125000 1136712 := joinSeg r245 (seg c246)
private theorem r247 : R 125000 1140808 := joinSeg r246 (seg c247)
private theorem r248 : R 125000 1144904 := joinSeg r247 (seg c248)
private theorem r249 : R 125000 1149000 := joinSeg r248 (seg c249)
private theorem r250 : R 125000 1153096 := joinSeg r249 (seg c250)
private theorem r251 : R 125000 1157192 := joinSeg r250 (seg c251)
private theorem r252 : R 125000 1161288 := joinSeg r251 (seg c252)
private theorem r253 : R 125000 1165384 := joinSeg r252 (seg c253)
private theorem r254 : R 125000 1169480 := joinSeg r253 (seg c254)
private theorem r255 : R 125000 1173576 := joinSeg r254 (seg c255)
private theorem r256 : R 125000 1177672 := joinSeg r255 (seg c256)
private theorem r257 : R 125000 1181768 := joinSeg r256 (seg c257)
private theorem r258 : R 125000 1185864 := joinSeg r257 (seg c258)
private theorem r259 : R 125000 1189960 := joinSeg r258 (seg c259)
private theorem r260 : R 125000 1194056 := joinSeg r259 (seg c260)
private theorem r261 : R 125000 1198152 := joinSeg r260 (seg c261)
private theorem r262 : R 125000 1202248 := joinSeg r261 (seg c262)
private theorem r263 : R 125000 1206344 := joinSeg r262 (seg c263)
private theorem r264 : R 125000 1210440 := joinSeg r263 (seg c264)
private theorem r265 : R 125000 1214536 := joinSeg r264 (seg c265)
private theorem r266 : R 125000 1218632 := joinSeg r265 (seg c266)
private theorem r267 : R 125000 1222728 := joinSeg r266 (seg c267)
private theorem r268 : R 125000 1226824 := joinSeg r267 (seg c268)
private theorem r269 : R 125000 1230920 := joinSeg r268 (seg c269)
private theorem r270 : R 125000 1235016 := joinSeg r269 (seg c270)
private theorem r271 : R 125000 1239112 := joinSeg r270 (seg c271)
private theorem r272 : R 125000 1243208 := joinSeg r271 (seg c272)
private theorem r273 : R 125000 1247304 := joinSeg r272 (seg c273)
private theorem r274 : R 125000 1251400 := joinSeg r273 (seg c274)
private theorem r275 : R 125000 1255496 := joinSeg r274 (seg c275)
private theorem r276 : R 125000 1259592 := joinSeg r275 (seg c276)
private theorem r277 : R 125000 1263688 := joinSeg r276 (seg c277)
private theorem r278 : R 125000 1267784 := joinSeg r277 (seg c278)
private theorem r279 : R 125000 1271880 := joinSeg r278 (seg c279)
private theorem r280 : R 125000 1275976 := joinSeg r279 (seg c280)
private theorem r281 : R 125000 1280072 := joinSeg r280 (seg c281)
private theorem r282 : R 125000 1284168 := joinSeg r281 (seg c282)
private theorem r283 : R 125000 1288264 := joinSeg r282 (seg c283)
private theorem r284 : R 125000 1292360 := joinSeg r283 (seg c284)
private theorem r285 : R 125000 1296456 := joinSeg r284 (seg c285)
private theorem r286 : R 125000 1300552 := joinSeg r285 (seg c286)
private theorem r287 : R 125000 1304648 := joinSeg r286 (seg c287)
private theorem r288 : R 125000 1308744 := joinSeg r287 (seg c288)
private theorem r289 : R 125000 1312840 := joinSeg r288 (seg c289)
private theorem r290 : R 125000 1316936 := joinSeg r289 (seg c290)
private theorem r291 : R 125000 1321032 := joinSeg r290 (seg c291)
private theorem r292 : R 125000 1325128 := joinSeg r291 (seg c292)
private theorem r293 : R 125000 1329224 := joinSeg r292 (seg c293)
private theorem r294 : R 125000 1333320 := joinSeg r293 (seg c294)
private theorem r295 : R 125000 1337416 := joinSeg r294 (seg c295)
private theorem r296 : R 125000 1341512 := joinSeg r295 (seg c296)
private theorem r297 : R 125000 1345608 := joinSeg r296 (seg c297)
private theorem r298 : R 125000 1349704 := joinSeg r297 (seg c298)
private theorem r299 : R 125000 1353800 := joinSeg r298 (seg c299)
private theorem r300 : R 125000 1357896 := joinSeg r299 (seg c300)
private theorem r301 : R 125000 1361992 := joinSeg r300 (seg c301)
private theorem r302 : R 125000 1366088 := joinSeg r301 (seg c302)
private theorem r303 : R 125000 1370184 := joinSeg r302 (seg c303)
private theorem r304 : R 125000 1374280 := joinSeg r303 (seg c304)
private theorem r305 : R 125000 1378376 := joinSeg r304 (seg c305)
private theorem r306 : R 125000 1382472 := joinSeg r305 (seg c306)
private theorem r307 : R 125000 1386568 := joinSeg r306 (seg c307)
private theorem r308 : R 125000 1390664 := joinSeg r307 (seg c308)
private theorem r309 : R 125000 1394760 := joinSeg r308 (seg c309)
private theorem r310 : R 125000 1398856 := joinSeg r309 (seg c310)
private theorem r311 : R 125000 1402952 := joinSeg r310 (seg c311)
private theorem r312 : R 125000 1407048 := joinSeg r311 (seg c312)
private theorem r313 : R 125000 1411144 := joinSeg r312 (seg c313)
private theorem r314 : R 125000 1415240 := joinSeg r313 (seg c314)
private theorem r315 : R 125000 1419336 := joinSeg r314 (seg c315)
private theorem r316 : R 125000 1423432 := joinSeg r315 (seg c316)
private theorem r317 : R 125000 1427528 := joinSeg r316 (seg c317)
private theorem r318 : R 125000 1431624 := joinSeg r317 (seg c318)
private theorem r319 : R 125000 1435720 := joinSeg r318 (seg c319)
private theorem r320 : R 125000 1439816 := joinSeg r319 (seg c320)
private theorem r321 : R 125000 1443912 := joinSeg r320 (seg c321)
private theorem r322 : R 125000 1448008 := joinSeg r321 (seg c322)
private theorem r323 : R 125000 1452104 := joinSeg r322 (seg c323)
private theorem r324 : R 125000 1456200 := joinSeg r323 (seg c324)
private theorem r325 : R 125000 1460296 := joinSeg r324 (seg c325)
private theorem r326 : R 125000 1464392 := joinSeg r325 (seg c326)
private theorem r327 : R 125000 1468488 := joinSeg r326 (seg c327)
private theorem r328 : R 125000 1472584 := joinSeg r327 (seg c328)
private theorem r329 : R 125000 1476680 := joinSeg r328 (seg c329)
private theorem r330 : R 125000 1480776 := joinSeg r329 (seg c330)
private theorem r331 : R 125000 1484872 := joinSeg r330 (seg c331)
private theorem r332 : R 125000 1488968 := joinSeg r331 (seg c332)
private theorem r333 : R 125000 1493064 := joinSeg r332 (seg c333)
private theorem r334 : R 125000 1497160 := joinSeg r333 (seg c334)
private theorem r335 : R 125000 1501256 := joinSeg r334 (seg c335)
private theorem r336 : R 125000 1505352 := joinSeg r335 (seg c336)
private theorem r337 : R 125000 1509448 := joinSeg r336 (seg c337)
private theorem r338 : R 125000 1513544 := joinSeg r337 (seg c338)
private theorem r339 : R 125000 1517640 := joinSeg r338 (seg c339)
private theorem r340 : R 125000 1521736 := joinSeg r339 (seg c340)
private theorem r341 : R 125000 1525832 := joinSeg r340 (seg c341)
private theorem r342 : R 125000 1529928 := joinSeg r341 (seg c342)
private theorem r343 : R 125000 1534024 := joinSeg r342 (seg c343)
private theorem r344 : R 125000 1538120 := joinSeg r343 (seg c344)
private theorem r345 : R 125000 1542216 := joinSeg r344 (seg c345)
private theorem r346 : R 125000 1546312 := joinSeg r345 (seg c346)
private theorem r347 : R 125000 1550408 := joinSeg r346 (seg c347)
private theorem r348 : R 125000 1554504 := joinSeg r347 (seg c348)
private theorem r349 : R 125000 1558600 := joinSeg r348 (seg c349)
private theorem r350 : R 125000 1562696 := joinSeg r349 (seg c350)
private theorem r351 : R 125000 1566792 := joinSeg r350 (seg c351)
private theorem r352 : R 125000 1570888 := joinSeg r351 (seg c352)
private theorem r353 : R 125000 1574984 := joinSeg r352 (seg c353)
private theorem r354 : R 125000 1579080 := joinSeg r353 (seg c354)
private theorem r355 : R 125000 1583176 := joinSeg r354 (seg c355)
private theorem r356 : R 125000 1587272 := joinSeg r355 (seg c356)
private theorem r357 : R 125000 1591368 := joinSeg r356 (seg c357)
private theorem r358 : R 125000 1595464 := joinSeg r357 (seg c358)
private theorem r359 : R 125000 1599560 := joinSeg r358 (seg c359)
private theorem r360 : R 125000 1603656 := joinSeg r359 (seg c360)
private theorem r361 : R 125000 1607752 := joinSeg r360 (seg c361)
private theorem r362 : R 125000 1611848 := joinSeg r361 (seg c362)
private theorem r363 : R 125000 1615944 := joinSeg r362 (seg c363)
private theorem r364 : R 125000 1620040 := joinSeg r363 (seg c364)
private theorem r365 : R 125000 1624136 := joinSeg r364 (seg c365)
private theorem r366 : R 125000 1628232 := joinSeg r365 (seg c366)
private theorem r367 : R 125000 1632328 := joinSeg r366 (seg c367)
private theorem r368 : R 125000 1636424 := joinSeg r367 (seg c368)
private theorem r369 : R 125000 1640520 := joinSeg r368 (seg c369)
private theorem r370 : R 125000 1644616 := joinSeg r369 (seg c370)
private theorem r371 : R 125000 1648712 := joinSeg r370 (seg c371)
private theorem r372 : R 125000 1652808 := joinSeg r371 (seg c372)
private theorem r373 : R 125000 1656904 := joinSeg r372 (seg c373)
private theorem r374 : R 125000 1661000 := joinSeg r373 (seg c374)
private theorem r375 : R 125000 1665096 := joinSeg r374 (seg c375)
private theorem r376 : R 125000 1669192 := joinSeg r375 (seg c376)
private theorem r377 : R 125000 1673288 := joinSeg r376 (seg c377)
private theorem r378 : R 125000 1677384 := joinSeg r377 (seg c378)
private theorem r379 : R 125000 1681480 := joinSeg r378 (seg c379)
private theorem r380 : R 125000 1685576 := joinSeg r379 (seg c380)
private theorem r381 : R 125000 1689672 := joinSeg r380 (seg c381)
private theorem r382 : R 125000 1693768 := joinSeg r381 (seg c382)
private theorem r383 : R 125000 1697864 := joinSeg r382 (seg c383)
private theorem r384 : R 125000 1701960 := joinSeg r383 (seg c384)
private theorem r385 : R 125000 1706056 := joinSeg r384 (seg c385)
private theorem r386 : R 125000 1710152 := joinSeg r385 (seg c386)
private theorem r387 : R 125000 1714248 := joinSeg r386 (seg c387)
private theorem r388 : R 125000 1718344 := joinSeg r387 (seg c388)
private theorem r389 : R 125000 1722440 := joinSeg r388 (seg c389)
private theorem r390 : R 125000 1726536 := joinSeg r389 (seg c390)
private theorem r391 : R 125000 1730632 := joinSeg r390 (seg c391)
private theorem r392 : R 125000 1734728 := joinSeg r391 (seg c392)
private theorem r393 : R 125000 1738824 := joinSeg r392 (seg c393)
private theorem r394 : R 125000 1742920 := joinSeg r393 (seg c394)
private theorem r395 : R 125000 1747016 := joinSeg r394 (seg c395)
private theorem r396 : R 125000 1751112 := joinSeg r395 (seg c396)
private theorem r397 : R 125000 1755208 := joinSeg r396 (seg c397)
private theorem r398 : R 125000 1759304 := joinSeg r397 (seg c398)
private theorem r399 : R 125000 1763400 := joinSeg r398 (seg c399)
private theorem r400 : R 125000 1767496 := joinSeg r399 (seg c400)
private theorem r401 : R 125000 1771592 := joinSeg r400 (seg c401)
private theorem r402 : R 125000 1775688 := joinSeg r401 (seg c402)
private theorem r403 : R 125000 1779784 := joinSeg r402 (seg c403)
private theorem r404 : R 125000 1783880 := joinSeg r403 (seg c404)
private theorem r405 : R 125000 1787976 := joinSeg r404 (seg c405)
private theorem r406 : R 125000 1792072 := joinSeg r405 (seg c406)
private theorem r407 : R 125000 1796168 := joinSeg r406 (seg c407)
private theorem r408 : R 125000 1800264 := joinSeg r407 (seg c408)
private theorem r409 : R 125000 1804360 := joinSeg r408 (seg c409)
private theorem r410 : R 125000 1808456 := joinSeg r409 (seg c410)
private theorem r411 : R 125000 1812552 := joinSeg r410 (seg c411)
private theorem r412 : R 125000 1816648 := joinSeg r411 (seg c412)
private theorem r413 : R 125000 1820744 := joinSeg r412 (seg c413)
private theorem r414 : R 125000 1824840 := joinSeg r413 (seg c414)
private theorem r415 : R 125000 1828936 := joinSeg r414 (seg c415)
private theorem r416 : R 125000 1833032 := joinSeg r415 (seg c416)
private theorem r417 : R 125000 1837128 := joinSeg r416 (seg c417)
private theorem r418 : R 125000 1841224 := joinSeg r417 (seg c418)
private theorem r419 : R 125000 1845320 := joinSeg r418 (seg c419)
private theorem r420 : R 125000 1849416 := joinSeg r419 (seg c420)
private theorem r421 : R 125000 1853512 := joinSeg r420 (seg c421)
private theorem r422 : R 125000 1857608 := joinSeg r421 (seg c422)
private theorem r423 : R 125000 1861704 := joinSeg r422 (seg c423)
private theorem r424 : R 125000 1865800 := joinSeg r423 (seg c424)
private theorem r425 : R 125000 1869896 := joinSeg r424 (seg c425)
private theorem r426 : R 125000 1873992 := joinSeg r425 (seg c426)
private theorem r427 : R 125000 1878088 := joinSeg r426 (seg c427)
private theorem r428 : R 125000 1882184 := joinSeg r427 (seg c428)
private theorem r429 : R 125000 1886280 := joinSeg r428 (seg c429)
private theorem r430 : R 125000 1890376 := joinSeg r429 (seg c430)
private theorem r431 : R 125000 1894472 := joinSeg r430 (seg c431)
private theorem r432 : R 125000 1898568 := joinSeg r431 (seg c432)
private theorem r433 : R 125000 1902664 := joinSeg r432 (seg c433)
private theorem r434 : R 125000 1906760 := joinSeg r433 (seg c434)
private theorem r435 : R 125000 1910856 := joinSeg r434 (seg c435)
private theorem r436 : R 125000 1914952 := joinSeg r435 (seg c436)
private theorem r437 : R 125000 1919048 := joinSeg r436 (seg c437)
private theorem r438 : R 125000 1923144 := joinSeg r437 (seg c438)
private theorem r439 : R 125000 1927240 := joinSeg r438 (seg c439)
private theorem r440 : R 125000 1931336 := joinSeg r439 (seg c440)
private theorem r441 : R 125000 1935432 := joinSeg r440 (seg c441)
private theorem r442 : R 125000 1939528 := joinSeg r441 (seg c442)
private theorem r443 : R 125000 1943624 := joinSeg r442 (seg c443)
private theorem r444 : R 125000 1947720 := joinSeg r443 (seg c444)
private theorem r445 : R 125000 1951816 := joinSeg r444 (seg c445)
private theorem r446 : R 125000 1955912 := joinSeg r445 (seg c446)
private theorem r447 : R 125000 1960008 := joinSeg r446 (seg c447)
private theorem r448 : R 125000 1964104 := joinSeg r447 (seg c448)
private theorem r449 : R 125000 1968200 := joinSeg r448 (seg c449)
private theorem r450 : R 125000 1972296 := joinSeg r449 (seg c450)
private theorem r451 : R 125000 1976392 := joinSeg r450 (seg c451)
private theorem r452 : R 125000 1980488 := joinSeg r451 (seg c452)
private theorem r453 : R 125000 1984584 := joinSeg r452 (seg c453)
private theorem r454 : R 125000 1988680 := joinSeg r453 (seg c454)
private theorem r455 : R 125000 1992776 := joinSeg r454 (seg c455)
private theorem r456 : R 125000 1996872 := joinSeg r455 (seg c456)
private theorem r457 : R 125000 2000968 := joinSeg r456 (seg c457)
private theorem r458 : R 125000 2005064 := joinSeg r457 (seg c458)
private theorem r459 : R 125000 2009160 := joinSeg r458 (seg c459)
private theorem r460 : R 125000 2013256 := joinSeg r459 (seg c460)
private theorem r461 : R 125000 2017352 := joinSeg r460 (seg c461)
private theorem r462 : R 125000 2021448 := joinSeg r461 (seg c462)
private theorem r463 : R 125000 2025544 := joinSeg r462 (seg c463)
private theorem r464 : R 125000 2029640 := joinSeg r463 (seg c464)
private theorem r465 : R 125000 2033736 := joinSeg r464 (seg c465)
private theorem r466 : R 125000 2037832 := joinSeg r465 (seg c466)
private theorem r467 : R 125000 2041928 := joinSeg r466 (seg c467)
private theorem r468 : R 125000 2046024 := joinSeg r467 (seg c468)
private theorem r469 : R 125000 2050120 := joinSeg r468 (seg c469)
private theorem r470 : R 125000 2054216 := joinSeg r469 (seg c470)
private theorem r471 : R 125000 2058312 := joinSeg r470 (seg c471)
private theorem r472 : R 125000 2062408 := joinSeg r471 (seg c472)
private theorem r473 : R 125000 2066504 := joinSeg r472 (seg c473)
private theorem r474 : R 125000 2070600 := joinSeg r473 (seg c474)
private theorem r475 : R 125000 2074696 := joinSeg r474 (seg c475)
private theorem r476 : R 125000 2078792 := joinSeg r475 (seg c476)
private theorem r477 : R 125000 2082888 := joinSeg r476 (seg c477)
private theorem r478 : R 125000 2086984 := joinSeg r477 (seg c478)
private theorem r479 : R 125000 2091080 := joinSeg r478 (seg c479)
private theorem r480 : R 125000 2095176 := joinSeg r479 (seg c480)
private theorem r481 : R 125000 2099272 := joinSeg r480 (seg c481)
private theorem r482 : R 125000 2103368 := joinSeg r481 (seg c482)
private theorem r483 : R 125000 2107464 := joinSeg r482 (seg c483)
private theorem r484 : R 125000 2111560 := joinSeg r483 (seg c484)
private theorem r485 : R 125000 2115656 := joinSeg r484 (seg c485)
private theorem r486 : R 125000 2119752 := joinSeg r485 (seg c486)
private theorem r487 : R 125000 2123848 := joinSeg r486 (seg c487)
private theorem r488 : R 125000 2127944 := joinSeg r487 (seg c488)
private theorem r489 : R 125000 2132040 := joinSeg r488 (seg c489)
private theorem r490 : R 125000 2136136 := joinSeg r489 (seg c490)
private theorem r491 : R 125000 2140232 := joinSeg r490 (seg c491)
private theorem r492 : R 125000 2144328 := joinSeg r491 (seg c492)
private theorem r493 : R 125000 2148424 := joinSeg r492 (seg c493)
private theorem r494 : R 125000 2152520 := joinSeg r493 (seg c494)
private theorem r495 : R 125000 2156616 := joinSeg r494 (seg c495)
private theorem r496 : R 125000 2160712 := joinSeg r495 (seg c496)
private theorem r497 : R 125000 2164808 := joinSeg r496 (seg c497)
private theorem r498 : R 125000 2168904 := joinSeg r497 (seg c498)
private theorem r499 : R 125000 2173000 := joinSeg r498 (seg c499)
private theorem r500 : R 125000 2177096 := joinSeg r499 (seg c500)
private theorem r501 : R 125000 2181192 := joinSeg r500 (seg c501)
private theorem r502 : R 125000 2185288 := joinSeg r501 (seg c502)
private theorem r503 : R 125000 2189384 := joinSeg r502 (seg c503)
private theorem r504 : R 125000 2193480 := joinSeg r503 (seg c504)
private theorem r505 : R 125000 2197576 := joinSeg r504 (seg c505)
private theorem r506 : R 125000 2201672 := joinSeg r505 (seg c506)
private theorem r507 : R 125000 2205768 := joinSeg r506 (seg c507)
private theorem r508 : R 125000 2209864 := joinSeg r507 (seg c508)
private theorem r509 : R 125000 2213960 := joinSeg r508 (seg c509)
private theorem r510 : R 125000 2218056 := joinSeg r509 (seg c510)
private theorem r511 : R 125000 2222152 := joinSeg r510 (seg c511)
private theorem r512 : R 125000 2226248 := joinSeg r511 (seg c512)
private theorem r513 : R 125000 2230344 := joinSeg r512 (seg c513)
private theorem r514 : R 125000 2234440 := joinSeg r513 (seg c514)
private theorem r515 : R 125000 2238536 := joinSeg r514 (seg c515)
private theorem r516 : R 125000 2242632 := joinSeg r515 (seg c516)
private theorem r517 : R 125000 2246728 := joinSeg r516 (seg c517)
private theorem r518 : R 125000 2250824 := joinSeg r517 (seg c518)
private theorem r519 : R 125000 2254920 := joinSeg r518 (seg c519)
private theorem r520 : R 125000 2259016 := joinSeg r519 (seg c520)
private theorem r521 : R 125000 2263112 := joinSeg r520 (seg c521)
private theorem r522 : R 125000 2267208 := joinSeg r521 (seg c522)
private theorem r523 : R 125000 2271304 := joinSeg r522 (seg c523)
private theorem r524 : R 125000 2275400 := joinSeg r523 (seg c524)
private theorem r525 : R 125000 2279496 := joinSeg r524 (seg c525)
private theorem r526 : R 125000 2283592 := joinSeg r525 (seg c526)
private theorem r527 : R 125000 2287688 := joinSeg r526 (seg c527)
private theorem r528 : R 125000 2291784 := joinSeg r527 (seg c528)
private theorem r529 : R 125000 2295880 := joinSeg r528 (seg c529)
private theorem r530 : R 125000 2299976 := joinSeg r529 (seg c530)
private theorem r531 : R 125000 2304072 := joinSeg r530 (seg c531)
private theorem r532 : R 125000 2308168 := joinSeg r531 (seg c532)
private theorem r533 : R 125000 2312264 := joinSeg r532 (seg c533)
private theorem r534 : R 125000 2316360 := joinSeg r533 (seg c534)
private theorem r535 : R 125000 2320456 := joinSeg r534 (seg c535)
private theorem r536 : R 125000 2324552 := joinSeg r535 (seg c536)
private theorem r537 : R 125000 2328648 := joinSeg r536 (seg c537)
private theorem r538 : R 125000 2332744 := joinSeg r537 (seg c538)
private theorem r539 : R 125000 2336840 := joinSeg r538 (seg c539)
private theorem r540 : R 125000 2340936 := joinSeg r539 (seg c540)
private theorem r541 : R 125000 2345032 := joinSeg r540 (seg c541)
private theorem r542 : R 125000 2349128 := joinSeg r541 (seg c542)
private theorem r543 : R 125000 2353224 := joinSeg r542 (seg c543)
private theorem r544 : R 125000 2357320 := joinSeg r543 (seg c544)
private theorem r545 : R 125000 2361416 := joinSeg r544 (seg c545)
private theorem r546 : R 125000 2365512 := joinSeg r545 (seg c546)
private theorem r547 : R 125000 2369608 := joinSeg r546 (seg c547)
private theorem r548 : R 125000 2373704 := joinSeg r547 (seg c548)
private theorem r549 : R 125000 2377800 := joinSeg r548 (seg c549)
private theorem r550 : R 125000 2381896 := joinSeg r549 (seg c550)
private theorem r551 : R 125000 2385992 := joinSeg r550 (seg c551)
private theorem r552 : R 125000 2390088 := joinSeg r551 (seg c552)
private theorem r553 : R 125000 2394184 := joinSeg r552 (seg c553)
private theorem r554 : R 125000 2398280 := joinSeg r553 (seg c554)
private theorem r555 : R 125000 2402376 := joinSeg r554 (seg c555)
private theorem r556 : R 125000 2406472 := joinSeg r555 (seg c556)
private theorem r557 : R 125000 2410568 := joinSeg r556 (seg c557)
private theorem r558 : R 125000 2414664 := joinSeg r557 (seg c558)
private theorem r559 : R 125000 2418760 := joinSeg r558 (seg c559)
private theorem r560 : R 125000 2422856 := joinSeg r559 (seg c560)
private theorem r561 : R 125000 2426952 := joinSeg r560 (seg c561)
private theorem r562 : R 125000 2431048 := joinSeg r561 (seg c562)
private theorem r563 : R 125000 2435144 := joinSeg r562 (seg c563)
private theorem r564 : R 125000 2439240 := joinSeg r563 (seg c564)
private theorem r565 : R 125000 2443336 := joinSeg r564 (seg c565)
private theorem r566 : R 125000 2447432 := joinSeg r565 (seg c566)
private theorem r567 : R 125000 2451528 := joinSeg r566 (seg c567)
private theorem r568 : R 125000 2455624 := joinSeg r567 (seg c568)
private theorem r569 : R 125000 2459720 := joinSeg r568 (seg c569)
private theorem r570 : R 125000 2463816 := joinSeg r569 (seg c570)
private theorem r571 : R 125000 2467912 := joinSeg r570 (seg c571)
private theorem r572 : R 125000 2472008 := joinSeg r571 (seg c572)
private theorem r573 : R 125000 2476104 := joinSeg r572 (seg c573)
private theorem r574 : R 125000 2480200 := joinSeg r573 (seg c574)
private theorem r575 : R 125000 2484296 := joinSeg r574 (seg c575)
private theorem r576 : R 125000 2488392 := joinSeg r575 (seg c576)
private theorem r577 : R 125000 2492488 := joinSeg r576 (seg c577)
private theorem r578 : R 125000 2496584 := joinSeg r577 (seg c578)
private theorem r579 : R 125000 2500680 := joinSeg r578 (seg c579)
private theorem r580 : R 125000 2504776 := joinSeg r579 (seg c580)
private theorem r581 : R 125000 2508872 := joinSeg r580 (seg c581)
private theorem r582 : R 125000 2512968 := joinSeg r581 (seg c582)
private theorem r583 : R 125000 2517064 := joinSeg r582 (seg c583)
private theorem r584 : R 125000 2521160 := joinSeg r583 (seg c584)
private theorem r585 : R 125000 2525256 := joinSeg r584 (seg c585)
private theorem r586 : R 125000 2529352 := joinSeg r585 (seg c586)
private theorem r587 : R 125000 2533448 := joinSeg r586 (seg c587)
private theorem r588 : R 125000 2537544 := joinSeg r587 (seg c588)
private theorem r589 : R 125000 2541640 := joinSeg r588 (seg c589)
private theorem r590 : R 125000 2545736 := joinSeg r589 (seg c590)
private theorem r591 : R 125000 2549832 := joinSeg r590 (seg c591)
private theorem r592 : R 125000 2553928 := joinSeg r591 (seg c592)
private theorem r593 : R 125000 2558024 := joinSeg r592 (seg c593)
private theorem r594 : R 125000 2562120 := joinSeg r593 (seg c594)
private theorem r595 : R 125000 2566216 := joinSeg r594 (seg c595)
private theorem r596 : R 125000 2570312 := joinSeg r595 (seg c596)
private theorem r597 : R 125000 2574408 := joinSeg r596 (seg c597)
private theorem r598 : R 125000 2578504 := joinSeg r597 (seg c598)
private theorem r599 : R 125000 2582600 := joinSeg r598 (seg c599)
private theorem r600 : R 125000 2586696 := joinSeg r599 (seg c600)
private theorem r601 : R 125000 2590792 := joinSeg r600 (seg c601)
private theorem r602 : R 125000 2594888 := joinSeg r601 (seg c602)
private theorem r603 : R 125000 2598984 := joinSeg r602 (seg c603)
private theorem r604 : R 125000 2603080 := joinSeg r603 (seg c604)
private theorem r605 : R 125000 2607176 := joinSeg r604 (seg c605)
private theorem r606 : R 125000 2611272 := joinSeg r605 (seg c606)
private theorem r607 : R 125000 2615368 := joinSeg r606 (seg c607)
private theorem r608 : R 125000 2619464 := joinSeg r607 (seg c608)
private theorem r609 : R 125000 2623560 := joinSeg r608 (seg c609)
private theorem r610 : R 125000 2627656 := joinSeg r609 (seg c610)
private theorem r611 : R 125000 2631752 := joinSeg r610 (seg c611)
private theorem r612 : R 125000 2635848 := joinSeg r611 (seg c612)
private theorem r613 : R 125000 2639944 := joinSeg r612 (seg c613)
private theorem r614 : R 125000 2644040 := joinSeg r613 (seg c614)
private theorem r615 : R 125000 2648136 := joinSeg r614 (seg c615)
private theorem r616 : R 125000 2652232 := joinSeg r615 (seg c616)
private theorem r617 : R 125000 2656328 := joinSeg r616 (seg c617)
private theorem r618 : R 125000 2660424 := joinSeg r617 (seg c618)
private theorem r619 : R 125000 2664520 := joinSeg r618 (seg c619)
private theorem r620 : R 125000 2668616 := joinSeg r619 (seg c620)
private theorem r621 : R 125000 2672712 := joinSeg r620 (seg c621)
private theorem r622 : R 125000 2676808 := joinSeg r621 (seg c622)
private theorem r623 : R 125000 2680904 := joinSeg r622 (seg c623)
private theorem r624 : R 125000 2685000 := joinSeg r623 (seg c624)
private theorem r625 : R 125000 2689096 := joinSeg r624 (seg c625)
private theorem r626 : R 125000 2693192 := joinSeg r625 (seg c626)
private theorem r627 : R 125000 2697288 := joinSeg r626 (seg c627)
private theorem r628 : R 125000 2701384 := joinSeg r627 (seg c628)
private theorem r629 : R 125000 2705480 := joinSeg r628 (seg c629)
private theorem r630 : R 125000 2709576 := joinSeg r629 (seg c630)
private theorem r631 : R 125000 2713672 := joinSeg r630 (seg c631)
private theorem r632 : R 125000 2717768 := joinSeg r631 (seg c632)
private theorem r633 : R 125000 2721864 := joinSeg r632 (seg c633)
private theorem r634 : R 125000 2725960 := joinSeg r633 (seg c634)
private theorem r635 : R 125000 2730056 := joinSeg r634 (seg c635)
private theorem r636 : R 125000 2734152 := joinSeg r635 (seg c636)
private theorem r637 : R 125000 2738248 := joinSeg r636 (seg c637)
private theorem r638 : R 125000 2742344 := joinSeg r637 (seg c638)
private theorem r639 : R 125000 2746440 := joinSeg r638 (seg c639)
private theorem r640 : R 125000 2750536 := joinSeg r639 (seg c640)
private theorem r641 : R 125000 2754632 := joinSeg r640 (seg c641)
private theorem r642 : R 125000 2758728 := joinSeg r641 (seg c642)
private theorem r643 : R 125000 2762824 := joinSeg r642 (seg c643)
private theorem r644 : R 125000 2766920 := joinSeg r643 (seg c644)
private theorem r645 : R 125000 2771016 := joinSeg r644 (seg c645)
private theorem r646 : R 125000 2775112 := joinSeg r645 (seg c646)
private theorem r647 : R 125000 2779208 := joinSeg r646 (seg c647)
private theorem r648 : R 125000 2783304 := joinSeg r647 (seg c648)
private theorem r649 : R 125000 2787400 := joinSeg r648 (seg c649)
private theorem r650 : R 125000 2791496 := joinSeg r649 (seg c650)
private theorem r651 : R 125000 2795592 := joinSeg r650 (seg c651)
private theorem r652 : R 125000 2799688 := joinSeg r651 (seg c652)
private theorem r653 : R 125000 2803784 := joinSeg r652 (seg c653)
private theorem r654 : R 125000 2807880 := joinSeg r653 (seg c654)
private theorem r655 : R 125000 2811976 := joinSeg r654 (seg c655)
private theorem r656 : R 125000 2816072 := joinSeg r655 (seg c656)
private theorem r657 : R 125000 2820168 := joinSeg r656 (seg c657)
private theorem r658 : R 125000 2824264 := joinSeg r657 (seg c658)
private theorem r659 : R 125000 2828360 := joinSeg r658 (seg c659)
private theorem r660 : R 125000 2832456 := joinSeg r659 (seg c660)
private theorem r661 : R 125000 2836552 := joinSeg r660 (seg c661)
private theorem r662 : R 125000 2840648 := joinSeg r661 (seg c662)
private theorem r663 : R 125000 2844744 := joinSeg r662 (seg c663)
private theorem r664 : R 125000 2848840 := joinSeg r663 (seg c664)
private theorem r665 : R 125000 2852936 := joinSeg r664 (seg c665)
private theorem r666 : R 125000 2857032 := joinSeg r665 (seg c666)
private theorem r667 : R 125000 2861128 := joinSeg r666 (seg c667)
private theorem r668 : R 125000 2865224 := joinSeg r667 (seg c668)
private theorem r669 : R 125000 2869320 := joinSeg r668 (seg c669)
private theorem r670 : R 125000 2873416 := joinSeg r669 (seg c670)
private theorem r671 : R 125000 2877512 := joinSeg r670 (seg c671)
private theorem r672 : R 125000 2881608 := joinSeg r671 (seg c672)
private theorem r673 : R 125000 2885704 := joinSeg r672 (seg c673)
private theorem r674 : R 125000 2889800 := joinSeg r673 (seg c674)
private theorem r675 : R 125000 2893896 := joinSeg r674 (seg c675)
private theorem r676 : R 125000 2897992 := joinSeg r675 (seg c676)
private theorem r677 : R 125000 2902088 := joinSeg r676 (seg c677)
private theorem r678 : R 125000 2906184 := joinSeg r677 (seg c678)
private theorem r679 : R 125000 2910280 := joinSeg r678 (seg c679)
private theorem r680 : R 125000 2914376 := joinSeg r679 (seg c680)
private theorem r681 : R 125000 2918472 := joinSeg r680 (seg c681)
private theorem r682 : R 125000 2922568 := joinSeg r681 (seg c682)
private theorem r683 : R 125000 2926664 := joinSeg r682 (seg c683)
private theorem r684 : R 125000 2930760 := joinSeg r683 (seg c684)
private theorem r685 : R 125000 2934856 := joinSeg r684 (seg c685)
private theorem r686 : R 125000 2938952 := joinSeg r685 (seg c686)
private theorem r687 : R 125000 2943048 := joinSeg r686 (seg c687)
private theorem r688 : R 125000 2947144 := joinSeg r687 (seg c688)
private theorem r689 : R 125000 2951240 := joinSeg r688 (seg c689)
private theorem r690 : R 125000 2955336 := joinSeg r689 (seg c690)
private theorem r691 : R 125000 2959432 := joinSeg r690 (seg c691)
private theorem r692 : R 125000 2963528 := joinSeg r691 (seg c692)
private theorem r693 : R 125000 2967624 := joinSeg r692 (seg c693)
private theorem r694 : R 125000 2971720 := joinSeg r693 (seg c694)
private theorem r695 : R 125000 2975816 := joinSeg r694 (seg c695)
private theorem r696 : R 125000 2979912 := joinSeg r695 (seg c696)
private theorem r697 : R 125000 2984008 := joinSeg r696 (seg c697)
private theorem r698 : R 125000 2988104 := joinSeg r697 (seg c698)
private theorem r699 : R 125000 2992200 := joinSeg r698 (seg c699)
private theorem r700 : R 125000 2996296 := joinSeg r699 (seg c700)
private theorem r701 : R 125000 3000392 := joinSeg r700 (seg c701)
private theorem r702 : R 125000 3004488 := joinSeg r701 (seg c702)
private theorem r703 : R 125000 3008584 := joinSeg r702 (seg c703)
private theorem r704 : R 125000 3012680 := joinSeg r703 (seg c704)
private theorem r705 : R 125000 3016776 := joinSeg r704 (seg c705)
private theorem r706 : R 125000 3020872 := joinSeg r705 (seg c706)
private theorem r707 : R 125000 3024968 := joinSeg r706 (seg c707)
private theorem r708 : R 125000 3029064 := joinSeg r707 (seg c708)
private theorem r709 : R 125000 3033160 := joinSeg r708 (seg c709)
private theorem r710 : R 125000 3037256 := joinSeg r709 (seg c710)
private theorem r711 : R 125000 3041352 := joinSeg r710 (seg c711)
private theorem r712 : R 125000 3045448 := joinSeg r711 (seg c712)
private theorem r713 : R 125000 3049544 := joinSeg r712 (seg c713)
private theorem r714 : R 125000 3053640 := joinSeg r713 (seg c714)
private theorem r715 : R 125000 3057736 := joinSeg r714 (seg c715)
private theorem r716 : R 125000 3061832 := joinSeg r715 (seg c716)
private theorem r717 : R 125000 3065928 := joinSeg r716 (seg c717)
private theorem r718 : R 125000 3070024 := joinSeg r717 (seg c718)
private theorem r719 : R 125000 3074120 := joinSeg r718 (seg c719)
private theorem r720 : R 125000 3078216 := joinSeg r719 (seg c720)
private theorem r721 : R 125000 3082312 := joinSeg r720 (seg c721)
private theorem r722 : R 125000 3086408 := joinSeg r721 (seg c722)
private theorem r723 : R 125000 3090504 := joinSeg r722 (seg c723)
private theorem r724 : R 125000 3094600 := joinSeg r723 (seg c724)
private theorem r725 : R 125000 3098696 := joinSeg r724 (seg c725)
private theorem r726 : R 125000 3102792 := joinSeg r725 (seg c726)
private theorem r727 : R 125000 3106888 := joinSeg r726 (seg c727)
private theorem r728 : R 125000 3110984 := joinSeg r727 (seg c728)
private theorem r729 : R 125000 3115080 := joinSeg r728 (seg c729)
private theorem r730 : R 125000 3119176 := joinSeg r729 (seg c730)
private theorem r731 : R 125000 3123272 := joinSeg r730 (seg c731)
private theorem r732 : R 125000 3127368 := joinSeg r731 (seg c732)
private theorem r733 : R 125000 3131464 := joinSeg r732 (seg c733)
private theorem r734 : R 125000 3135560 := joinSeg r733 (seg c734)
private theorem r735 : R 125000 3139656 := joinSeg r734 (seg c735)
private theorem r736 : R 125000 3143752 := joinSeg r735 (seg c736)
private theorem r737 : R 125000 3147848 := joinSeg r736 (seg c737)
private theorem r738 : R 125000 3151944 := joinSeg r737 (seg c738)
private theorem r739 : R 125000 3156040 := joinSeg r738 (seg c739)
private theorem r740 : R 125000 3160136 := joinSeg r739 (seg c740)
private theorem r741 : R 125000 3164232 := joinSeg r740 (seg c741)
private theorem r742 : R 125000 3168328 := joinSeg r741 (seg c742)
private theorem r743 : R 125000 3172424 := joinSeg r742 (seg c743)
private theorem r744 : R 125000 3176520 := joinSeg r743 (seg c744)
private theorem r745 : R 125000 3180616 := joinSeg r744 (seg c745)
private theorem r746 : R 125000 3184712 := joinSeg r745 (seg c746)
private theorem r747 : R 125000 3188808 := joinSeg r746 (seg c747)
private theorem r748 : R 125000 3192904 := joinSeg r747 (seg c748)
private theorem r749 : R 125000 3197000 := joinSeg r748 (seg c749)
private theorem r750 : R 125000 3201096 := joinSeg r749 (seg c750)
private theorem r751 : R 125000 3205192 := joinSeg r750 (seg c751)
private theorem r752 : R 125000 3209288 := joinSeg r751 (seg c752)
private theorem r753 : R 125000 3213384 := joinSeg r752 (seg c753)
private theorem r754 : R 125000 3217480 := joinSeg r753 (seg c754)
private theorem r755 : R 125000 3221576 := joinSeg r754 (seg c755)
private theorem r756 : R 125000 3225672 := joinSeg r755 (seg c756)
private theorem r757 : R 125000 3229768 := joinSeg r756 (seg c757)
private theorem r758 : R 125000 3233864 := joinSeg r757 (seg c758)
private theorem r759 : R 125000 3237960 := joinSeg r758 (seg c759)
private theorem r760 : R 125000 3242056 := joinSeg r759 (seg c760)
private theorem r761 : R 125000 3246152 := joinSeg r760 (seg c761)
private theorem r762 : R 125000 3250248 := joinSeg r761 (seg c762)
private theorem r763 : R 125000 3254344 := joinSeg r762 (seg c763)
private theorem r764 : R 125000 3258440 := joinSeg r763 (seg c764)
private theorem r765 : R 125000 3262536 := joinSeg r764 (seg c765)
private theorem r766 : R 125000 3266632 := joinSeg r765 (seg c766)
private theorem r767 : R 125000 3270728 := joinSeg r766 (seg c767)
private theorem r768 : R 125000 3274824 := joinSeg r767 (seg c768)
private theorem r769 : R 125000 3278920 := joinSeg r768 (seg c769)
private theorem r770 : R 125000 3283016 := joinSeg r769 (seg c770)
private theorem r771 : R 125000 3287112 := joinSeg r770 (seg c771)
private theorem r772 : R 125000 3291208 := joinSeg r771 (seg c772)
private theorem r773 : R 125000 3295304 := joinSeg r772 (seg c773)
private theorem r774 : R 125000 3299400 := joinSeg r773 (seg c774)
private theorem r775 : R 125000 3303496 := joinSeg r774 (seg c775)
private theorem r776 : R 125000 3307592 := joinSeg r775 (seg c776)
private theorem r777 : R 125000 3311688 := joinSeg r776 (seg c777)
private theorem r778 : R 125000 3315784 := joinSeg r777 (seg c778)
private theorem r779 : R 125000 3319880 := joinSeg r778 (seg c779)
private theorem r780 : R 125000 3323976 := joinSeg r779 (seg c780)
private theorem r781 : R 125000 3328072 := joinSeg r780 (seg c781)
private theorem r782 : R 125000 3332168 := joinSeg r781 (seg c782)
private theorem r783 : R 125000 3336264 := joinSeg r782 (seg c783)
private theorem r784 : R 125000 3340360 := joinSeg r783 (seg c784)
private theorem r785 : R 125000 3344456 := joinSeg r784 (seg c785)
private theorem r786 : R 125000 3348552 := joinSeg r785 (seg c786)
private theorem r787 : R 125000 3352648 := joinSeg r786 (seg c787)
private theorem r788 : R 125000 3356744 := joinSeg r787 (seg c788)
private theorem r789 : R 125000 3360840 := joinSeg r788 (seg c789)
private theorem r790 : R 125000 3364936 := joinSeg r789 (seg c790)
private theorem r791 : R 125000 3369032 := joinSeg r790 (seg c791)
private theorem r792 : R 125000 3373128 := joinSeg r791 (seg c792)
private theorem r793 : R 125000 3377224 := joinSeg r792 (seg c793)
private theorem r794 : R 125000 3381320 := joinSeg r793 (seg c794)
private theorem r795 : R 125000 3385416 := joinSeg r794 (seg c795)
private theorem r796 : R 125000 3389512 := joinSeg r795 (seg c796)
private theorem r797 : R 125000 3393608 := joinSeg r796 (seg c797)
private theorem r798 : R 125000 3397704 := joinSeg r797 (seg c798)
private theorem r799 : R 125000 3401800 := joinSeg r798 (seg c799)
private theorem r800 : R 125000 3405896 := joinSeg r799 (seg c800)
private theorem r801 : R 125000 3409992 := joinSeg r800 (seg c801)
private theorem r802 : R 125000 3414088 := joinSeg r801 (seg c802)
private theorem r803 : R 125000 3418184 := joinSeg r802 (seg c803)
private theorem r804 : R 125000 3422280 := joinSeg r803 (seg c804)
private theorem r805 : R 125000 3426376 := joinSeg r804 (seg c805)
private theorem r806 : R 125000 3430472 := joinSeg r805 (seg c806)
private theorem r807 : R 125000 3434568 := joinSeg r806 (seg c807)
private theorem r808 : R 125000 3438664 := joinSeg r807 (seg c808)
private theorem r809 : R 125000 3442760 := joinSeg r808 (seg c809)
private theorem r810 : R 125000 3446856 := joinSeg r809 (seg c810)
private theorem r811 : R 125000 3450952 := joinSeg r810 (seg c811)
private theorem r812 : R 125000 3455048 := joinSeg r811 (seg c812)
private theorem r813 : R 125000 3459144 := joinSeg r812 (seg c813)
private theorem r814 : R 125000 3463240 := joinSeg r813 (seg c814)
private theorem r815 : R 125000 3467336 := joinSeg r814 (seg c815)
private theorem r816 : R 125000 3471432 := joinSeg r815 (seg c816)
private theorem r817 : R 125000 3475528 := joinSeg r816 (seg c817)
private theorem r818 : R 125000 3479624 := joinSeg r817 (seg c818)
private theorem r819 : R 125000 3483720 := joinSeg r818 (seg c819)
private theorem r820 : R 125000 3487816 := joinSeg r819 (seg c820)
private theorem r821 : R 125000 3491912 := joinSeg r820 (seg c821)
private theorem r822 : R 125000 3496008 := joinSeg r821 (seg c822)
private theorem r823 : R 125000 3500104 := joinSeg r822 (seg c823)
private theorem r824 : R 125000 3504200 := joinSeg r823 (seg c824)
private theorem r825 : R 125000 3508296 := joinSeg r824 (seg c825)
private theorem r826 : R 125000 3512392 := joinSeg r825 (seg c826)
private theorem r827 : R 125000 3516488 := joinSeg r826 (seg c827)
private theorem r828 : R 125000 3520584 := joinSeg r827 (seg c828)
private theorem r829 : R 125000 3524680 := joinSeg r828 (seg c829)
private theorem r830 : R 125000 3528776 := joinSeg r829 (seg c830)
private theorem r831 : R 125000 3532872 := joinSeg r830 (seg c831)
private theorem r832 : R 125000 3536968 := joinSeg r831 (seg c832)
private theorem r833 : R 125000 3541064 := joinSeg r832 (seg c833)
private theorem r834 : R 125000 3545160 := joinSeg r833 (seg c834)
private theorem r835 : R 125000 3549256 := joinSeg r834 (seg c835)
private theorem r836 : R 125000 3553352 := joinSeg r835 (seg c836)
private theorem r837 : R 125000 3557448 := joinSeg r836 (seg c837)
private theorem r838 : R 125000 3561544 := joinSeg r837 (seg c838)
private theorem r839 : R 125000 3565640 := joinSeg r838 (seg c839)
private theorem r840 : R 125000 3569736 := joinSeg r839 (seg c840)
private theorem r841 : R 125000 3573832 := joinSeg r840 (seg c841)
private theorem r842 : R 125000 3577928 := joinSeg r841 (seg c842)
private theorem r843 : R 125000 3582024 := joinSeg r842 (seg c843)
private theorem r844 : R 125000 3586120 := joinSeg r843 (seg c844)
private theorem r845 : R 125000 3590216 := joinSeg r844 (seg c845)
private theorem r846 : R 125000 3594312 := joinSeg r845 (seg c846)
private theorem r847 : R 125000 3598408 := joinSeg r846 (seg c847)
private theorem r848 : R 125000 3602504 := joinSeg r847 (seg c848)
private theorem r849 : R 125000 3606600 := joinSeg r848 (seg c849)
private theorem r850 : R 125000 3610696 := joinSeg r849 (seg c850)
private theorem r851 : R 125000 3614792 := joinSeg r850 (seg c851)
private theorem r852 : R 125000 3618888 := joinSeg r851 (seg c852)
private theorem r853 : R 125000 3622984 := joinSeg r852 (seg c853)
private theorem r854 : R 125000 3627080 := joinSeg r853 (seg c854)
private theorem r855 : R 125000 3631176 := joinSeg r854 (seg c855)
private theorem r856 : R 125000 3635272 := joinSeg r855 (seg c856)
private theorem r857 : R 125000 3639368 := joinSeg r856 (seg c857)
private theorem r858 : R 125000 3643464 := joinSeg r857 (seg c858)
private theorem r859 : R 125000 3647560 := joinSeg r858 (seg c859)
private theorem r860 : R 125000 3651656 := joinSeg r859 (seg c860)
private theorem r861 : R 125000 3655752 := joinSeg r860 (seg c861)
private theorem r862 : R 125000 3659848 := joinSeg r861 (seg c862)
private theorem r863 : R 125000 3663944 := joinSeg r862 (seg c863)
private theorem r864 : R 125000 3668040 := joinSeg r863 (seg c864)
private theorem r865 : R 125000 3672136 := joinSeg r864 (seg c865)
private theorem r866 : R 125000 3676232 := joinSeg r865 (seg c866)
private theorem r867 : R 125000 3680328 := joinSeg r866 (seg c867)
private theorem r868 : R 125000 3684424 := joinSeg r867 (seg c868)
private theorem r869 : R 125000 3688520 := joinSeg r868 (seg c869)
private theorem r870 : R 125000 3692616 := joinSeg r869 (seg c870)
private theorem r871 : R 125000 3696712 := joinSeg r870 (seg c871)
private theorem r872 : R 125000 3700808 := joinSeg r871 (seg c872)
private theorem r873 : R 125000 3704904 := joinSeg r872 (seg c873)
private theorem r874 : R 125000 3709000 := joinSeg r873 (seg c874)
private theorem r875 : R 125000 3713096 := joinSeg r874 (seg c875)
private theorem r876 : R 125000 3717192 := joinSeg r875 (seg c876)
private theorem r877 : R 125000 3721288 := joinSeg r876 (seg c877)
private theorem r878 : R 125000 3725384 := joinSeg r877 (seg c878)
private theorem r879 : R 125000 3729480 := joinSeg r878 (seg c879)
private theorem r880 : R 125000 3733576 := joinSeg r879 (seg c880)
private theorem r881 : R 125000 3737672 := joinSeg r880 (seg c881)
private theorem r882 : R 125000 3741768 := joinSeg r881 (seg c882)
private theorem r883 : R 125000 3745864 := joinSeg r882 (seg c883)
private theorem r884 : R 125000 3749960 := joinSeg r883 (seg c884)
private theorem r885 : R 125000 3754056 := joinSeg r884 (seg c885)
private theorem r886 : R 125000 3758152 := joinSeg r885 (seg c886)
private theorem r887 : R 125000 3762248 := joinSeg r886 (seg c887)
private theorem r888 : R 125000 3766344 := joinSeg r887 (seg c888)
private theorem r889 : R 125000 3770440 := joinSeg r888 (seg c889)
private theorem r890 : R 125000 3774536 := joinSeg r889 (seg c890)
private theorem r891 : R 125000 3778632 := joinSeg r890 (seg c891)
private theorem r892 : R 125000 3782728 := joinSeg r891 (seg c892)
private theorem r893 : R 125000 3786824 := joinSeg r892 (seg c893)
private theorem r894 : R 125000 3790920 := joinSeg r893 (seg c894)
private theorem r895 : R 125000 3795016 := joinSeg r894 (seg c895)
private theorem r896 : R 125000 3799112 := joinSeg r895 (seg c896)
private theorem r897 : R 125000 3803208 := joinSeg r896 (seg c897)
private theorem r898 : R 125000 3807304 := joinSeg r897 (seg c898)
private theorem r899 : R 125000 3811400 := joinSeg r898 (seg c899)
private theorem r900 : R 125000 3815496 := joinSeg r899 (seg c900)
private theorem r901 : R 125000 3819592 := joinSeg r900 (seg c901)
private theorem r902 : R 125000 3823688 := joinSeg r901 (seg c902)
private theorem r903 : R 125000 3827784 := joinSeg r902 (seg c903)
private theorem r904 : R 125000 3831880 := joinSeg r903 (seg c904)
private theorem r905 : R 125000 3835976 := joinSeg r904 (seg c905)
private theorem r906 : R 125000 3840072 := joinSeg r905 (seg c906)
private theorem r907 : R 125000 3844168 := joinSeg r906 (seg c907)
private theorem r908 : R 125000 3848264 := joinSeg r907 (seg c908)
private theorem r909 : R 125000 3852360 := joinSeg r908 (seg c909)
private theorem r910 : R 125000 3856456 := joinSeg r909 (seg c910)
private theorem r911 : R 125000 3860552 := joinSeg r910 (seg c911)
private theorem r912 : R 125000 3864648 := joinSeg r911 (seg c912)
private theorem r913 : R 125000 3868744 := joinSeg r912 (seg c913)
private theorem r914 : R 125000 3872840 := joinSeg r913 (seg c914)
private theorem r915 : R 125000 3876936 := joinSeg r914 (seg c915)
private theorem r916 : R 125000 3881032 := joinSeg r915 (seg c916)
private theorem r917 : R 125000 3885128 := joinSeg r916 (seg c917)
private theorem r918 : R 125000 3889224 := joinSeg r917 (seg c918)
private theorem r919 : R 125000 3893320 := joinSeg r918 (seg c919)
private theorem r920 : R 125000 3897416 := joinSeg r919 (seg c920)
private theorem r921 : R 125000 3901512 := joinSeg r920 (seg c921)
private theorem r922 : R 125000 3905608 := joinSeg r921 (seg c922)
private theorem r923 : R 125000 3909704 := joinSeg r922 (seg c923)
private theorem r924 : R 125000 3913800 := joinSeg r923 (seg c924)
private theorem r925 : R 125000 3917896 := joinSeg r924 (seg c925)
private theorem r926 : R 125000 3921992 := joinSeg r925 (seg c926)
private theorem r927 : R 125000 3926088 := joinSeg r926 (seg c927)
private theorem r928 : R 125000 3930184 := joinSeg r927 (seg c928)
private theorem r929 : R 125000 3934280 := joinSeg r928 (seg c929)

theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1.H1 :=
  fun i lo hi => r929 i lo (by omega)
