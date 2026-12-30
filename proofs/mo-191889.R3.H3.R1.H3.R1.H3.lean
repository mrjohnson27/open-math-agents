import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1
import Mathlib

-- Credit: @benfavre
-- Kernel evaluation of the composite index over the whole block range, in
-- 4096-wide blocks joined by block_sound. Idiom follows the sibling range proofs.

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.compositeIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 6814189 12 = true := by decide +kernel
private theorem c1 : B 6818285 12 = true := by decide +kernel
private theorem c2 : B 6822381 12 = true := by decide +kernel
private theorem c3 : B 6826477 12 = true := by decide +kernel
private theorem c4 : B 6830573 12 = true := by decide +kernel
private theorem c5 : B 6834669 12 = true := by decide +kernel
private theorem c6 : B 6838765 12 = true := by decide +kernel
private theorem c7 : B 6842861 12 = true := by decide +kernel
private theorem c8 : B 6846957 12 = true := by decide +kernel
private theorem c9 : B 6851053 12 = true := by decide +kernel
private theorem c10 : B 6855149 12 = true := by decide +kernel
private theorem c11 : B 6859245 12 = true := by decide +kernel
private theorem c12 : B 6863341 12 = true := by decide +kernel
private theorem c13 : B 6867437 12 = true := by decide +kernel
private theorem c14 : B 6871533 12 = true := by decide +kernel
private theorem c15 : B 6875629 12 = true := by decide +kernel
private theorem c16 : B 6879725 12 = true := by decide +kernel
private theorem c17 : B 6883821 12 = true := by decide +kernel
private theorem c18 : B 6887917 12 = true := by decide +kernel
private theorem c19 : B 6892013 12 = true := by decide +kernel
private theorem c20 : B 6896109 12 = true := by decide +kernel
private theorem c21 : B 6900205 12 = true := by decide +kernel
private theorem c22 : B 6904301 12 = true := by decide +kernel
private theorem c23 : B 6908397 12 = true := by decide +kernel
private theorem c24 : B 6912493 12 = true := by decide +kernel
private theorem c25 : B 6916589 12 = true := by decide +kernel
private theorem c26 : B 6920685 12 = true := by decide +kernel
private theorem c27 : B 6924781 12 = true := by decide +kernel
private theorem c28 : B 6928877 12 = true := by decide +kernel
private theorem c29 : B 6932973 12 = true := by decide +kernel
private theorem c30 : B 6937069 12 = true := by decide +kernel
private theorem c31 : B 6941165 12 = true := by decide +kernel
private theorem c32 : B 6945261 12 = true := by decide +kernel
private theorem c33 : B 6949357 12 = true := by decide +kernel
private theorem c34 : B 6953453 12 = true := by decide +kernel
private theorem c35 : B 6957549 12 = true := by decide +kernel
private theorem c36 : B 6961645 12 = true := by decide +kernel
private theorem c37 : B 6965741 12 = true := by decide +kernel
private theorem c38 : B 6969837 12 = true := by decide +kernel
private theorem c39 : B 6973933 12 = true := by decide +kernel
private theorem c40 : B 6978029 12 = true := by decide +kernel
private theorem c41 : B 6982125 12 = true := by decide +kernel
private theorem c42 : B 6986221 12 = true := by decide +kernel
private theorem c43 : B 6990317 12 = true := by decide +kernel
private theorem c44 : B 6994413 12 = true := by decide +kernel
private theorem c45 : B 6998509 12 = true := by decide +kernel
private theorem c46 : B 7002605 12 = true := by decide +kernel
private theorem c47 : B 7006701 12 = true := by decide +kernel
private theorem c48 : B 7010797 12 = true := by decide +kernel
private theorem c49 : B 7014893 12 = true := by decide +kernel
private theorem c50 : B 7018989 12 = true := by decide +kernel
private theorem c51 : B 7023085 12 = true := by decide +kernel
private theorem c52 : B 7027181 12 = true := by decide +kernel
private theorem c53 : B 7031277 12 = true := by decide +kernel
private theorem c54 : B 7035373 12 = true := by decide +kernel
private theorem c55 : B 7039469 12 = true := by decide +kernel
private theorem c56 : B 7043565 12 = true := by decide +kernel
private theorem c57 : B 7047661 12 = true := by decide +kernel
private theorem c58 : B 7051757 12 = true := by decide +kernel
private theorem c59 : B 7055853 12 = true := by decide +kernel
private theorem c60 : B 7059949 12 = true := by decide +kernel
private theorem c61 : B 7064045 12 = true := by decide +kernel
private theorem c62 : B 7068141 12 = true := by decide +kernel
private theorem c63 : B 7072237 12 = true := by decide +kernel
private theorem c64 : B 7076333 12 = true := by decide +kernel
private theorem c65 : B 7080429 12 = true := by decide +kernel
private theorem c66 : B 7084525 12 = true := by decide +kernel
private theorem c67 : B 7088621 12 = true := by decide +kernel
private theorem c68 : B 7092717 12 = true := by decide +kernel
private theorem c69 : B 7096813 12 = true := by decide +kernel
private theorem c70 : B 7100909 12 = true := by decide +kernel
private theorem c71 : B 7105005 12 = true := by decide +kernel
private theorem c72 : B 7109101 12 = true := by decide +kernel
private theorem c73 : B 7113197 12 = true := by decide +kernel
private theorem c74 : B 7117293 12 = true := by decide +kernel
private theorem c75 : B 7121389 12 = true := by decide +kernel
private theorem c76 : B 7125485 12 = true := by decide +kernel
private theorem c77 : B 7129581 12 = true := by decide +kernel
private theorem c78 : B 7133677 12 = true := by decide +kernel
private theorem c79 : B 7137773 12 = true := by decide +kernel
private theorem c80 : B 7141869 12 = true := by decide +kernel
private theorem c81 : B 7145965 12 = true := by decide +kernel
private theorem c82 : B 7150061 12 = true := by decide +kernel
private theorem c83 : B 7154157 12 = true := by decide +kernel
private theorem c84 : B 7158253 12 = true := by decide +kernel
private theorem c85 : B 7162349 12 = true := by decide +kernel
private theorem c86 : B 7166445 12 = true := by decide +kernel
private theorem c87 : B 7170541 12 = true := by decide +kernel
private theorem c88 : B 7174637 12 = true := by decide +kernel
private theorem c89 : B 7178733 12 = true := by decide +kernel
private theorem c90 : B 7182829 12 = true := by decide +kernel
private theorem c91 : B 7186925 12 = true := by decide +kernel
private theorem c92 : B 7191021 12 = true := by decide +kernel
private theorem c93 : B 7195117 12 = true := by decide +kernel
private theorem c94 : B 7199213 12 = true := by decide +kernel
private theorem c95 : B 7203309 12 = true := by decide +kernel
private theorem c96 : B 7207405 12 = true := by decide +kernel
private theorem c97 : B 7211501 12 = true := by decide +kernel
private theorem c98 : B 7215597 12 = true := by decide +kernel
private theorem c99 : B 7219693 12 = true := by decide +kernel
private theorem c100 : B 7223789 12 = true := by decide +kernel
private theorem c101 : B 7227885 12 = true := by decide +kernel
private theorem c102 : B 7231981 12 = true := by decide +kernel
private theorem c103 : B 7236077 12 = true := by decide +kernel
private theorem c104 : B 7240173 12 = true := by decide +kernel
private theorem c105 : B 7244269 12 = true := by decide +kernel
private theorem c106 : B 7248365 12 = true := by decide +kernel
private theorem c107 : B 7252461 12 = true := by decide +kernel
private theorem c108 : B 7256557 12 = true := by decide +kernel
private theorem c109 : B 7260653 12 = true := by decide +kernel
private theorem c110 : B 7264749 12 = true := by decide +kernel
private theorem c111 : B 7268845 12 = true := by decide +kernel
private theorem c112 : B 7272941 12 = true := by decide +kernel
private theorem c113 : B 7277037 12 = true := by decide +kernel
private theorem c114 : B 7281133 12 = true := by decide +kernel
private theorem c115 : B 7285229 12 = true := by decide +kernel
private theorem c116 : B 7289325 12 = true := by decide +kernel
private theorem c117 : B 7293421 12 = true := by decide +kernel
private theorem c118 : B 7297517 12 = true := by decide +kernel
private theorem c119 : B 7301613 12 = true := by decide +kernel
private theorem c120 : B 7305709 12 = true := by decide +kernel
private theorem c121 : B 7309805 12 = true := by decide +kernel
private theorem c122 : B 7313901 12 = true := by decide +kernel
private theorem c123 : B 7317997 12 = true := by decide +kernel
private theorem c124 : B 7322093 12 = true := by decide +kernel
private theorem c125 : B 7326189 12 = true := by decide +kernel
private theorem c126 : B 7330285 12 = true := by decide +kernel
private theorem c127 : B 7334381 12 = true := by decide +kernel
private theorem c128 : B 7338477 12 = true := by decide +kernel
private theorem c129 : B 7342573 12 = true := by decide +kernel
private theorem c130 : B 7346669 12 = true := by decide +kernel
private theorem c131 : B 7350765 12 = true := by decide +kernel
private theorem c132 : B 7354861 12 = true := by decide +kernel
private theorem c133 : B 7358957 12 = true := by decide +kernel
private theorem c134 : B 7363053 12 = true := by decide +kernel
private theorem c135 : B 7367149 12 = true := by decide +kernel
private theorem c136 : B 7371245 12 = true := by decide +kernel
private theorem c137 : B 7375341 12 = true := by decide +kernel
private theorem c138 : B 7379437 12 = true := by decide +kernel
private theorem c139 : B 7383533 12 = true := by decide +kernel
private theorem c140 : B 7387629 12 = true := by decide +kernel
private theorem c141 : B 7391725 12 = true := by decide +kernel
private theorem c142 : B 7395821 12 = true := by decide +kernel
private theorem c143 : B 7399917 12 = true := by decide +kernel
private theorem c144 : B 7404013 12 = true := by decide +kernel
private theorem c145 : B 7408109 12 = true := by decide +kernel
private theorem c146 : B 7412205 12 = true := by decide +kernel
private theorem c147 : B 7416301 12 = true := by decide +kernel
private theorem c148 : B 7420397 12 = true := by decide +kernel
private theorem c149 : B 7424493 12 = true := by decide +kernel
private theorem c150 : B 7428589 12 = true := by decide +kernel
private theorem c151 : B 7432685 12 = true := by decide +kernel
private theorem c152 : B 7436781 12 = true := by decide +kernel
private theorem c153 : B 7440877 12 = true := by decide +kernel
private theorem c154 : B 7444973 12 = true := by decide +kernel
private theorem c155 : B 7449069 12 = true := by decide +kernel
private theorem c156 : B 7453165 12 = true := by decide +kernel
private theorem c157 : B 7457261 12 = true := by decide +kernel
private theorem c158 : B 7461357 12 = true := by decide +kernel
private theorem c159 : B 7465453 12 = true := by decide +kernel
private theorem c160 : B 7469549 12 = true := by decide +kernel
private theorem c161 : B 7473645 12 = true := by decide +kernel
private theorem c162 : B 7477741 12 = true := by decide +kernel
private theorem c163 : B 7481837 12 = true := by decide +kernel
private theorem c164 : B 7485933 12 = true := by decide +kernel
private theorem c165 : B 7490029 12 = true := by decide +kernel
private theorem c166 : B 7494125 12 = true := by decide +kernel
private theorem c167 : B 7498221 12 = true := by decide +kernel
private theorem c168 : B 7502317 12 = true := by decide +kernel
private theorem c169 : B 7506413 12 = true := by decide +kernel
private theorem c170 : B 7510509 12 = true := by decide +kernel
private theorem c171 : B 7514605 12 = true := by decide +kernel
private theorem c172 : B 7518701 12 = true := by decide +kernel
private theorem c173 : B 7522797 12 = true := by decide +kernel
private theorem c174 : B 7526893 12 = true := by decide +kernel
private theorem c175 : B 7530989 12 = true := by decide +kernel
private theorem c176 : B 7535085 12 = true := by decide +kernel
private theorem c177 : B 7539181 12 = true := by decide +kernel
private theorem c178 : B 7543277 12 = true := by decide +kernel
private theorem c179 : B 7547373 12 = true := by decide +kernel
private theorem c180 : B 7551469 12 = true := by decide +kernel
private theorem c181 : B 7555565 12 = true := by decide +kernel
private theorem c182 : B 7559661 12 = true := by decide +kernel
private theorem c183 : B 7563757 12 = true := by decide +kernel
private theorem c184 : B 7567853 12 = true := by decide +kernel
private theorem c185 : B 7571949 12 = true := by decide +kernel
private theorem c186 : B 7576045 12 = true := by decide +kernel
private theorem c187 : B 7580141 12 = true := by decide +kernel
private theorem c188 : B 7584237 12 = true := by decide +kernel
private theorem c189 : B 7588333 12 = true := by decide +kernel
private theorem c190 : B 7592429 12 = true := by decide +kernel
private theorem c191 : B 7596525 12 = true := by decide +kernel
private theorem c192 : B 7600621 12 = true := by decide +kernel
private theorem c193 : B 7604717 12 = true := by decide +kernel
private theorem c194 : B 7608813 12 = true := by decide +kernel
private theorem c195 : B 7612909 12 = true := by decide +kernel
private theorem c196 : B 7617005 12 = true := by decide +kernel
private theorem c197 : B 7621101 12 = true := by decide +kernel
private theorem c198 : B 7625197 12 = true := by decide +kernel
private theorem c199 : B 7629293 12 = true := by decide +kernel
private theorem c200 : B 7633389 12 = true := by decide +kernel
private theorem c201 : B 7637485 12 = true := by decide +kernel
private theorem c202 : B 7641581 12 = true := by decide +kernel
private theorem c203 : B 7645677 12 = true := by decide +kernel
private theorem c204 : B 7649773 12 = true := by decide +kernel
private theorem c205 : B 7653869 12 = true := by decide +kernel
private theorem c206 : B 7657965 12 = true := by decide +kernel
private theorem c207 : B 7662061 12 = true := by decide +kernel
private theorem c208 : B 7666157 12 = true := by decide +kernel
private theorem c209 : B 7670253 12 = true := by decide +kernel
private theorem c210 : B 7674349 12 = true := by decide +kernel
private theorem c211 : B 7678445 12 = true := by decide +kernel
private theorem c212 : B 7682541 12 = true := by decide +kernel
private theorem c213 : B 7686637 12 = true := by decide +kernel
private theorem c214 : B 7690733 12 = true := by decide +kernel
private theorem c215 : B 7694829 12 = true := by decide +kernel
private theorem c216 : B 7698925 12 = true := by decide +kernel
private theorem c217 : B 7703021 12 = true := by decide +kernel
private theorem c218 : B 7707117 12 = true := by decide +kernel
private theorem c219 : B 7711213 12 = true := by decide +kernel
private theorem c220 : B 7715309 12 = true := by decide +kernel
private theorem c221 : B 7719405 12 = true := by decide +kernel
private theorem c222 : B 7723501 12 = true := by decide +kernel
private theorem c223 : B 7727597 12 = true := by decide +kernel
private theorem c224 : B 7731693 12 = true := by decide +kernel
private theorem c225 : B 7735789 12 = true := by decide +kernel
private theorem c226 : B 7739885 12 = true := by decide +kernel
private theorem c227 : B 7743981 12 = true := by decide +kernel
private theorem c228 : B 7748077 12 = true := by decide +kernel
private theorem c229 : B 7752173 12 = true := by decide +kernel
private theorem c230 : B 7756269 12 = true := by decide +kernel
private theorem c231 : B 7760365 12 = true := by decide +kernel
private theorem c232 : B 7764461 12 = true := by decide +kernel
private theorem c233 : B 7768557 12 = true := by decide +kernel
private theorem c234 : B 7772653 12 = true := by decide +kernel
private theorem c235 : B 7776749 12 = true := by decide +kernel
private theorem c236 : B 7780845 12 = true := by decide +kernel
private theorem c237 : B 7784941 12 = true := by decide +kernel
private theorem c238 : B 7789037 12 = true := by decide +kernel
private theorem c239 : B 7793133 12 = true := by decide +kernel
private theorem c240 : B 7797229 12 = true := by decide +kernel
private theorem c241 : B 7801325 12 = true := by decide +kernel
private theorem c242 : B 7805421 12 = true := by decide +kernel
private theorem c243 : B 7809517 12 = true := by decide +kernel
private theorem c244 : B 7813613 12 = true := by decide +kernel
private theorem c245 : B 7817709 12 = true := by decide +kernel
private theorem c246 : B 7821805 12 = true := by decide +kernel
private theorem c247 : B 7825901 12 = true := by decide +kernel
private theorem c248 : B 7829997 12 = true := by decide +kernel
private theorem c249 : B 7834093 12 = true := by decide +kernel
private theorem c250 : B 7838189 12 = true := by decide +kernel
private theorem c251 : B 7842285 12 = true := by decide +kernel
private theorem c252 : B 7846381 12 = true := by decide +kernel
private theorem c253 : B 7850477 12 = true := by decide +kernel
private theorem c254 : B 7854573 12 = true := by decide +kernel
private theorem c255 : B 7858669 12 = true := by decide +kernel
private theorem c256 : B 7862765 12 = true := by decide +kernel
private theorem c257 : B 7866861 12 = true := by decide +kernel
private theorem c258 : B 7870957 12 = true := by decide +kernel
private theorem c259 : B 7875053 12 = true := by decide +kernel
private theorem c260 : B 7879149 12 = true := by decide +kernel
private theorem c261 : B 7883245 12 = true := by decide +kernel
private theorem c262 : B 7887341 12 = true := by decide +kernel
private theorem c263 : B 7891437 12 = true := by decide +kernel
private theorem c264 : B 7895533 12 = true := by decide +kernel
private theorem c265 : B 7899629 12 = true := by decide +kernel
private theorem c266 : B 7903725 12 = true := by decide +kernel
private theorem c267 : B 7907821 12 = true := by decide +kernel
private theorem c268 : B 7911917 12 = true := by decide +kernel
private theorem c269 : B 7916013 12 = true := by decide +kernel
private theorem c270 : B 7920109 12 = true := by decide +kernel
private theorem c271 : B 7924205 12 = true := by decide +kernel
private theorem c272 : B 7928301 12 = true := by decide +kernel
private theorem c273 : B 7932397 12 = true := by decide +kernel
private theorem c274 : B 7936493 12 = true := by decide +kernel
private theorem c275 : B 7940589 12 = true := by decide +kernel
private theorem c276 : B 7944685 12 = true := by decide +kernel
private theorem c277 : B 7948781 12 = true := by decide +kernel
private theorem c278 : B 7952877 12 = true := by decide +kernel
private theorem c279 : B 7956973 12 = true := by decide +kernel
private theorem c280 : B 7961069 12 = true := by decide +kernel
private theorem c281 : B 7965165 12 = true := by decide +kernel
private theorem c282 : B 7969261 12 = true := by decide +kernel
private theorem c283 : B 7973357 12 = true := by decide +kernel
private theorem c284 : B 7977453 12 = true := by decide +kernel
private theorem c285 : B 7981549 12 = true := by decide +kernel
private theorem c286 : B 7985645 12 = true := by decide +kernel
private theorem c287 : B 7989741 12 = true := by decide +kernel
private theorem c288 : B 7993837 12 = true := by decide +kernel
private theorem c289 : B 7997933 12 = true := by decide +kernel
private theorem c290 : B 8002029 12 = true := by decide +kernel
private theorem c291 : B 8006125 12 = true := by decide +kernel
private theorem c292 : B 8010221 12 = true := by decide +kernel
private theorem c293 : B 8014317 12 = true := by decide +kernel
private theorem c294 : B 8018413 12 = true := by decide +kernel
private theorem c295 : B 8022509 12 = true := by decide +kernel
private theorem c296 : B 8026605 12 = true := by decide +kernel
private theorem c297 : B 8030701 12 = true := by decide +kernel
private theorem c298 : B 8034797 12 = true := by decide +kernel
private theorem c299 : B 8038893 12 = true := by decide +kernel
private theorem c300 : B 8042989 12 = true := by decide +kernel
private theorem c301 : B 8047085 12 = true := by decide +kernel
private theorem c302 : B 8051181 12 = true := by decide +kernel
private theorem c303 : B 8055277 12 = true := by decide +kernel
private theorem c304 : B 8059373 12 = true := by decide +kernel
private theorem c305 : B 8063469 12 = true := by decide +kernel
private theorem c306 : B 8067565 12 = true := by decide +kernel
private theorem c307 : B 8071661 12 = true := by decide +kernel
private theorem c308 : B 8075757 12 = true := by decide +kernel
private theorem c309 : B 8079853 12 = true := by decide +kernel
private theorem c310 : B 8083949 12 = true := by decide +kernel
private theorem c311 : B 8088045 12 = true := by decide +kernel
private theorem c312 : B 8092141 12 = true := by decide +kernel
private theorem c313 : B 8096237 12 = true := by decide +kernel
private theorem c314 : B 8100333 12 = true := by decide +kernel
private theorem c315 : B 8104429 12 = true := by decide +kernel
private theorem c316 : B 8108525 12 = true := by decide +kernel
private theorem c317 : B 8112621 12 = true := by decide +kernel
private theorem c318 : B 8116717 12 = true := by decide +kernel
private theorem c319 : B 8120813 12 = true := by decide +kernel
private theorem c320 : B 8124909 12 = true := by decide +kernel
private theorem c321 : B 8129005 12 = true := by decide +kernel
private theorem c322 : B 8133101 12 = true := by decide +kernel
private theorem c323 : B 8137197 12 = true := by decide +kernel
private theorem c324 : B 8141293 12 = true := by decide +kernel
private theorem c325 : B 8145389 12 = true := by decide +kernel
private theorem c326 : B 8149485 12 = true := by decide +kernel
private theorem c327 : B 8153581 12 = true := by decide +kernel
private theorem c328 : B 8157677 12 = true := by decide +kernel
private theorem c329 : B 8161773 12 = true := by decide +kernel
private theorem c330 : B 8165869 12 = true := by decide +kernel
private theorem c331 : B 8169965 12 = true := by decide +kernel
private theorem c332 : B 8174061 12 = true := by decide +kernel
private theorem c333 : B 8178157 12 = true := by decide +kernel
private theorem c334 : B 8182253 12 = true := by decide +kernel
private theorem c335 : B 8186349 12 = true := by decide +kernel
private theorem c336 : B 8190445 12 = true := by decide +kernel
private theorem c337 : B 8194541 12 = true := by decide +kernel
private theorem c338 : B 8198637 12 = true := by decide +kernel
private theorem c339 : B 8202733 12 = true := by decide +kernel
private theorem c340 : B 8206829 12 = true := by decide +kernel
private theorem c341 : B 8210925 12 = true := by decide +kernel
private theorem c342 : B 8215021 12 = true := by decide +kernel
private theorem c343 : B 8219117 12 = true := by decide +kernel
private theorem c344 : B 8223213 12 = true := by decide +kernel
private theorem c345 : B 8227309 12 = true := by decide +kernel
private theorem c346 : B 8231405 12 = true := by decide +kernel
private theorem c347 : B 8235501 12 = true := by decide +kernel
private theorem c348 : B 8239597 12 = true := by decide +kernel
private theorem c349 : B 8243693 12 = true := by decide +kernel
private theorem c350 : B 8247789 12 = true := by decide +kernel
private theorem c351 : B 8251885 12 = true := by decide +kernel
private theorem c352 : B 8255981 12 = true := by decide +kernel
private theorem c353 : B 8260077 12 = true := by decide +kernel
private theorem c354 : B 8264173 12 = true := by decide +kernel
private theorem c355 : B 8268269 12 = true := by decide +kernel
private theorem c356 : B 8272365 12 = true := by decide +kernel
private theorem c357 : B 8276461 12 = true := by decide +kernel
private theorem c358 : B 8280557 12 = true := by decide +kernel
private theorem c359 : B 8284653 12 = true := by decide +kernel
private theorem c360 : B 8288749 12 = true := by decide +kernel
private theorem c361 : B 8292845 12 = true := by decide +kernel
private theorem c362 : B 8296941 12 = true := by decide +kernel
private theorem c363 : B 8301037 12 = true := by decide +kernel
private theorem c364 : B 8305133 12 = true := by decide +kernel
private theorem c365 : B 8309229 12 = true := by decide +kernel
private theorem c366 : B 8313325 12 = true := by decide +kernel
private theorem c367 : B 8317421 12 = true := by decide +kernel
private theorem c368 : B 8321517 12 = true := by decide +kernel
private theorem c369 : B 8325613 12 = true := by decide +kernel
private theorem c370 : B 8329709 12 = true := by decide +kernel
private theorem c371 : B 8333805 12 = true := by decide +kernel
private theorem c372 : B 8337901 12 = true := by decide +kernel
private theorem c373 : B 8341997 12 = true := by decide +kernel
private theorem c374 : B 8346093 12 = true := by decide +kernel
private theorem c375 : B 8350189 12 = true := by decide +kernel
private theorem c376 : B 8354285 12 = true := by decide +kernel
private theorem c377 : B 8358381 12 = true := by decide +kernel
private theorem c378 : B 8362477 12 = true := by decide +kernel
private theorem c379 : B 8366573 12 = true := by decide +kernel
private theorem c380 : B 8370669 12 = true := by decide +kernel
private theorem c381 : B 8374765 12 = true := by decide +kernel
private theorem c382 : B 8378861 12 = true := by decide +kernel
private theorem c383 : B 8382957 12 = true := by decide +kernel
private theorem c384 : B 8387053 12 = true := by decide +kernel
private theorem c385 : B 8391149 12 = true := by decide +kernel
private theorem c386 : B 8395245 12 = true := by decide +kernel
private theorem c387 : B 8399341 12 = true := by decide +kernel
private theorem c388 : B 8403437 12 = true := by decide +kernel
private theorem c389 : B 8407533 12 = true := by decide +kernel
private theorem c390 : B 8411629 12 = true := by decide +kernel
private theorem c391 : B 8415725 12 = true := by decide +kernel
private theorem c392 : B 8419821 12 = true := by decide +kernel
private theorem c393 : B 8423917 12 = true := by decide +kernel
private theorem c394 : B 8428013 12 = true := by decide +kernel
private theorem c395 : B 8432109 12 = true := by decide +kernel
private theorem c396 : B 8436205 12 = true := by decide +kernel
private theorem c397 : B 8440301 12 = true := by decide +kernel
private theorem c398 : B 8444397 12 = true := by decide +kernel
private theorem c399 : B 8448493 12 = true := by decide +kernel
private theorem c400 : B 8452589 12 = true := by decide +kernel
private theorem c401 : B 8456685 12 = true := by decide +kernel
private theorem c402 : B 8460781 12 = true := by decide +kernel
private theorem c403 : B 8464877 12 = true := by decide +kernel
private theorem c404 : B 8468973 12 = true := by decide +kernel
private theorem c405 : B 8473069 12 = true := by decide +kernel
private theorem c406 : B 8477165 12 = true := by decide +kernel
private theorem c407 : B 8481261 12 = true := by decide +kernel
private theorem c408 : B 8485357 12 = true := by decide +kernel
private theorem c409 : B 8489453 12 = true := by decide +kernel
private theorem c410 : B 8493549 12 = true := by decide +kernel
private theorem c411 : B 8497645 12 = true := by decide +kernel
private theorem c412 : B 8501741 12 = true := by decide +kernel
private theorem c413 : B 8505837 12 = true := by decide +kernel
private theorem c414 : B 8509933 12 = true := by decide +kernel
private theorem c415 : B 8514029 12 = true := by decide +kernel
private theorem c416 : B 8518125 12 = true := by decide +kernel
private theorem c417 : B 8522221 12 = true := by decide +kernel
private theorem c418 : B 8526317 12 = true := by decide +kernel
private theorem c419 : B 8530413 12 = true := by decide +kernel
private theorem c420 : B 8534509 12 = true := by decide +kernel
private theorem c421 : B 8538605 12 = true := by decide +kernel
private theorem c422 : B 8542701 12 = true := by decide +kernel
private theorem c423 : B 8546797 12 = true := by decide +kernel
private theorem c424 : B 8550893 12 = true := by decide +kernel
private theorem c425 : B 8554989 12 = true := by decide +kernel
private theorem c426 : B 8559085 12 = true := by decide +kernel
private theorem c427 : B 8563181 12 = true := by decide +kernel
private theorem c428 : B 8567277 12 = true := by decide +kernel
private theorem c429 : B 8571373 12 = true := by decide +kernel
private theorem c430 : B 8575469 12 = true := by decide +kernel
private theorem c431 : B 8579565 12 = true := by decide +kernel
private theorem c432 : B 8583661 12 = true := by decide +kernel
private theorem c433 : B 8587757 12 = true := by decide +kernel
private theorem c434 : B 8591853 12 = true := by decide +kernel
private theorem c435 : B 8595949 12 = true := by decide +kernel
private theorem c436 : B 8600045 12 = true := by decide +kernel
private theorem c437 : B 8604141 12 = true := by decide +kernel
private theorem c438 : B 8608237 12 = true := by decide +kernel
private theorem c439 : B 8612333 12 = true := by decide +kernel
private theorem c440 : B 8616429 12 = true := by decide +kernel
private theorem c441 : B 8620525 12 = true := by decide +kernel
private theorem c442 : B 8624621 12 = true := by decide +kernel
private theorem c443 : B 8628717 12 = true := by decide +kernel
private theorem c444 : B 8632813 12 = true := by decide +kernel
private theorem c445 : B 8636909 12 = true := by decide +kernel
private theorem c446 : B 8641005 12 = true := by decide +kernel
private theorem c447 : B 8645101 12 = true := by decide +kernel
private theorem c448 : B 8649197 12 = true := by decide +kernel
private theorem c449 : B 8653293 12 = true := by decide +kernel
private theorem c450 : B 8657389 12 = true := by decide +kernel
private theorem c451 : B 8661485 12 = true := by decide +kernel
private theorem c452 : B 8665581 12 = true := by decide +kernel
private theorem c453 : B 8669677 12 = true := by decide +kernel
private theorem c454 : B 8673773 12 = true := by decide +kernel
private theorem c455 : B 8677869 12 = true := by decide +kernel
private theorem c456 : B 8681965 12 = true := by decide +kernel
private theorem c457 : B 8686061 12 = true := by decide +kernel
private theorem c458 : B 8690157 12 = true := by decide +kernel
private theorem c459 : B 8694253 12 = true := by decide +kernel
private theorem c460 : B 8698349 12 = true := by decide +kernel
private theorem c461 : B 8702445 12 = true := by decide +kernel
private theorem c462 : B 8706541 12 = true := by decide +kernel
private theorem c463 : B 8710637 12 = true := by decide +kernel
private theorem c464 : B 8714733 12 = true := by decide +kernel
private theorem c465 : B 8718829 12 = true := by decide +kernel
private theorem c466 : B 8722925 12 = true := by decide +kernel
private theorem c467 : B 8727021 12 = true := by decide +kernel
private theorem c468 : B 8731117 12 = true := by decide +kernel
private theorem c469 : B 8735213 12 = true := by decide +kernel
private theorem c470 : B 8739309 12 = true := by decide +kernel
private theorem c471 : B 8743405 12 = true := by decide +kernel
private theorem c472 : B 8747501 12 = true := by decide +kernel
private theorem c473 : B 8751597 12 = true := by decide +kernel
private theorem c474 : B 8755693 12 = true := by decide +kernel
private theorem c475 : B 8759789 12 = true := by decide +kernel
private theorem c476 : B 8763885 12 = true := by decide +kernel
private theorem c477 : B 8767981 12 = true := by decide +kernel
private theorem c478 : B 8772077 12 = true := by decide +kernel
private theorem c479 : B 8776173 12 = true := by decide +kernel
private theorem c480 : B 8780269 12 = true := by decide +kernel
private theorem c481 : B 8784365 12 = true := by decide +kernel
private theorem c482 : B 8788461 12 = true := by decide +kernel
private theorem c483 : B 8792557 12 = true := by decide +kernel
private theorem c484 : B 8796653 12 = true := by decide +kernel
private theorem c485 : B 8800749 12 = true := by decide +kernel
private theorem c486 : B 8804845 12 = true := by decide +kernel
private theorem c487 : B 8808941 12 = true := by decide +kernel
private theorem c488 : B 8813037 12 = true := by decide +kernel
private theorem c489 : B 8817133 12 = true := by decide +kernel
private theorem c490 : B 8821229 12 = true := by decide +kernel
private theorem c491 : B 8825325 12 = true := by decide +kernel
private theorem c492 : B 8829421 12 = true := by decide +kernel
private theorem c493 : B 8833517 12 = true := by decide +kernel
private theorem c494 : B 8837613 12 = true := by decide +kernel
private theorem c495 : B 8841709 12 = true := by decide +kernel
private theorem c496 : B 8845805 12 = true := by decide +kernel
private theorem c497 : B 8849901 12 = true := by decide +kernel
private theorem c498 : B 8853997 12 = true := by decide +kernel
private theorem c499 : B 8858093 12 = true := by decide +kernel
private theorem c500 : B 8862189 12 = true := by decide +kernel
private theorem c501 : B 8866285 12 = true := by decide +kernel
private theorem c502 : B 8870381 12 = true := by decide +kernel
private theorem c503 : B 8874477 12 = true := by decide +kernel
private theorem c504 : B 8878573 12 = true := by decide +kernel
private theorem c505 : B 8882669 12 = true := by decide +kernel
private theorem c506 : B 8886765 12 = true := by decide +kernel
private theorem c507 : B 8890861 12 = true := by decide +kernel
private theorem c508 : B 8894957 12 = true := by decide +kernel
private theorem c509 : B 8899053 12 = true := by decide +kernel
private theorem c510 : B 8903149 12 = true := by decide +kernel
private theorem c511 : B 8907245 12 = true := by decide +kernel
private theorem c512 : B 8911341 12 = true := by decide +kernel
private theorem c513 : B 8915437 12 = true := by decide +kernel
private theorem c514 : B 8919533 12 = true := by decide +kernel
private theorem c515 : B 8923629 12 = true := by decide +kernel
private theorem c516 : B 8927725 12 = true := by decide +kernel
private theorem c517 : B 8931821 12 = true := by decide +kernel
private theorem c518 : B 8935917 12 = true := by decide +kernel
private theorem c519 : B 8940013 12 = true := by decide +kernel
private theorem c520 : B 8944109 12 = true := by decide +kernel
private theorem c521 : B 8948205 12 = true := by decide +kernel
private theorem c522 : B 8952301 12 = true := by decide +kernel
private theorem c523 : B 8956397 12 = true := by decide +kernel
private theorem c524 : B 8960493 12 = true := by decide +kernel
private theorem c525 : B 8964589 12 = true := by decide +kernel
private theorem c526 : B 8968685 12 = true := by decide +kernel
private theorem c527 : B 8972781 12 = true := by decide +kernel
private theorem c528 : B 8976877 12 = true := by decide +kernel
private theorem c529 : B 8980973 12 = true := by decide +kernel
private theorem c530 : B 8985069 12 = true := by decide +kernel
private theorem c531 : B 8989165 12 = true := by decide +kernel
private theorem c532 : B 8993261 12 = true := by decide +kernel
private theorem c533 : B 8997357 12 = true := by decide +kernel
private theorem c534 : B 9001453 12 = true := by decide +kernel
private theorem c535 : B 9005549 12 = true := by decide +kernel
private theorem c536 : B 9009645 12 = true := by decide +kernel
private theorem c537 : B 9013741 12 = true := by decide +kernel
private theorem c538 : B 9017837 12 = true := by decide +kernel
private theorem c539 : B 9021933 12 = true := by decide +kernel
private theorem c540 : B 9026029 12 = true := by decide +kernel
private theorem c541 : B 9030125 12 = true := by decide +kernel
private theorem c542 : B 9034221 12 = true := by decide +kernel
private theorem c543 : B 9038317 12 = true := by decide +kernel
private theorem c544 : B 9042413 12 = true := by decide +kernel
private theorem c545 : B 9046509 12 = true := by decide +kernel
private theorem c546 : B 9050605 12 = true := by decide +kernel
private theorem c547 : B 9054701 12 = true := by decide +kernel
private theorem c548 : B 9058797 12 = true := by decide +kernel
private theorem c549 : B 9062893 12 = true := by decide +kernel
private theorem c550 : B 9066989 12 = true := by decide +kernel
private theorem c551 : B 9071085 12 = true := by decide +kernel
private theorem c552 : B 9075181 12 = true := by decide +kernel
private theorem c553 : B 9079277 12 = true := by decide +kernel
private theorem c554 : B 9083373 12 = true := by decide +kernel
private theorem c555 : B 9087469 12 = true := by decide +kernel
private theorem c556 : B 9091565 12 = true := by decide +kernel
private theorem c557 : B 9095661 12 = true := by decide +kernel
private theorem c558 : B 9099757 12 = true := by decide +kernel
private theorem c559 : B 9103853 12 = true := by decide +kernel
private theorem c560 : B 9107949 12 = true := by decide +kernel
private theorem c561 : B 9112045 12 = true := by decide +kernel
private theorem c562 : B 9116141 12 = true := by decide +kernel
private theorem c563 : B 9120237 12 = true := by decide +kernel
private theorem c564 : B 9124333 12 = true := by decide +kernel
private theorem c565 : B 9128429 12 = true := by decide +kernel
private theorem c566 : B 9132525 12 = true := by decide +kernel
private theorem c567 : B 9136621 12 = true := by decide +kernel
private theorem c568 : B 9140717 12 = true := by decide +kernel
private theorem c569 : B 9144813 12 = true := by decide +kernel
private theorem c570 : B 9148909 12 = true := by decide +kernel
private theorem c571 : B 9153005 12 = true := by decide +kernel

private theorem r0 : R 6814189 6818285 := seg c0
private theorem r1 : R 6814189 6822381 := joinSeg r0 (seg c1)
private theorem r2 : R 6814189 6826477 := joinSeg r1 (seg c2)
private theorem r3 : R 6814189 6830573 := joinSeg r2 (seg c3)
private theorem r4 : R 6814189 6834669 := joinSeg r3 (seg c4)
private theorem r5 : R 6814189 6838765 := joinSeg r4 (seg c5)
private theorem r6 : R 6814189 6842861 := joinSeg r5 (seg c6)
private theorem r7 : R 6814189 6846957 := joinSeg r6 (seg c7)
private theorem r8 : R 6814189 6851053 := joinSeg r7 (seg c8)
private theorem r9 : R 6814189 6855149 := joinSeg r8 (seg c9)
private theorem r10 : R 6814189 6859245 := joinSeg r9 (seg c10)
private theorem r11 : R 6814189 6863341 := joinSeg r10 (seg c11)
private theorem r12 : R 6814189 6867437 := joinSeg r11 (seg c12)
private theorem r13 : R 6814189 6871533 := joinSeg r12 (seg c13)
private theorem r14 : R 6814189 6875629 := joinSeg r13 (seg c14)
private theorem r15 : R 6814189 6879725 := joinSeg r14 (seg c15)
private theorem r16 : R 6814189 6883821 := joinSeg r15 (seg c16)
private theorem r17 : R 6814189 6887917 := joinSeg r16 (seg c17)
private theorem r18 : R 6814189 6892013 := joinSeg r17 (seg c18)
private theorem r19 : R 6814189 6896109 := joinSeg r18 (seg c19)
private theorem r20 : R 6814189 6900205 := joinSeg r19 (seg c20)
private theorem r21 : R 6814189 6904301 := joinSeg r20 (seg c21)
private theorem r22 : R 6814189 6908397 := joinSeg r21 (seg c22)
private theorem r23 : R 6814189 6912493 := joinSeg r22 (seg c23)
private theorem r24 : R 6814189 6916589 := joinSeg r23 (seg c24)
private theorem r25 : R 6814189 6920685 := joinSeg r24 (seg c25)
private theorem r26 : R 6814189 6924781 := joinSeg r25 (seg c26)
private theorem r27 : R 6814189 6928877 := joinSeg r26 (seg c27)
private theorem r28 : R 6814189 6932973 := joinSeg r27 (seg c28)
private theorem r29 : R 6814189 6937069 := joinSeg r28 (seg c29)
private theorem r30 : R 6814189 6941165 := joinSeg r29 (seg c30)
private theorem r31 : R 6814189 6945261 := joinSeg r30 (seg c31)
private theorem r32 : R 6814189 6949357 := joinSeg r31 (seg c32)
private theorem r33 : R 6814189 6953453 := joinSeg r32 (seg c33)
private theorem r34 : R 6814189 6957549 := joinSeg r33 (seg c34)
private theorem r35 : R 6814189 6961645 := joinSeg r34 (seg c35)
private theorem r36 : R 6814189 6965741 := joinSeg r35 (seg c36)
private theorem r37 : R 6814189 6969837 := joinSeg r36 (seg c37)
private theorem r38 : R 6814189 6973933 := joinSeg r37 (seg c38)
private theorem r39 : R 6814189 6978029 := joinSeg r38 (seg c39)
private theorem r40 : R 6814189 6982125 := joinSeg r39 (seg c40)
private theorem r41 : R 6814189 6986221 := joinSeg r40 (seg c41)
private theorem r42 : R 6814189 6990317 := joinSeg r41 (seg c42)
private theorem r43 : R 6814189 6994413 := joinSeg r42 (seg c43)
private theorem r44 : R 6814189 6998509 := joinSeg r43 (seg c44)
private theorem r45 : R 6814189 7002605 := joinSeg r44 (seg c45)
private theorem r46 : R 6814189 7006701 := joinSeg r45 (seg c46)
private theorem r47 : R 6814189 7010797 := joinSeg r46 (seg c47)
private theorem r48 : R 6814189 7014893 := joinSeg r47 (seg c48)
private theorem r49 : R 6814189 7018989 := joinSeg r48 (seg c49)
private theorem r50 : R 6814189 7023085 := joinSeg r49 (seg c50)
private theorem r51 : R 6814189 7027181 := joinSeg r50 (seg c51)
private theorem r52 : R 6814189 7031277 := joinSeg r51 (seg c52)
private theorem r53 : R 6814189 7035373 := joinSeg r52 (seg c53)
private theorem r54 : R 6814189 7039469 := joinSeg r53 (seg c54)
private theorem r55 : R 6814189 7043565 := joinSeg r54 (seg c55)
private theorem r56 : R 6814189 7047661 := joinSeg r55 (seg c56)
private theorem r57 : R 6814189 7051757 := joinSeg r56 (seg c57)
private theorem r58 : R 6814189 7055853 := joinSeg r57 (seg c58)
private theorem r59 : R 6814189 7059949 := joinSeg r58 (seg c59)
private theorem r60 : R 6814189 7064045 := joinSeg r59 (seg c60)
private theorem r61 : R 6814189 7068141 := joinSeg r60 (seg c61)
private theorem r62 : R 6814189 7072237 := joinSeg r61 (seg c62)
private theorem r63 : R 6814189 7076333 := joinSeg r62 (seg c63)
private theorem r64 : R 6814189 7080429 := joinSeg r63 (seg c64)
private theorem r65 : R 6814189 7084525 := joinSeg r64 (seg c65)
private theorem r66 : R 6814189 7088621 := joinSeg r65 (seg c66)
private theorem r67 : R 6814189 7092717 := joinSeg r66 (seg c67)
private theorem r68 : R 6814189 7096813 := joinSeg r67 (seg c68)
private theorem r69 : R 6814189 7100909 := joinSeg r68 (seg c69)
private theorem r70 : R 6814189 7105005 := joinSeg r69 (seg c70)
private theorem r71 : R 6814189 7109101 := joinSeg r70 (seg c71)
private theorem r72 : R 6814189 7113197 := joinSeg r71 (seg c72)
private theorem r73 : R 6814189 7117293 := joinSeg r72 (seg c73)
private theorem r74 : R 6814189 7121389 := joinSeg r73 (seg c74)
private theorem r75 : R 6814189 7125485 := joinSeg r74 (seg c75)
private theorem r76 : R 6814189 7129581 := joinSeg r75 (seg c76)
private theorem r77 : R 6814189 7133677 := joinSeg r76 (seg c77)
private theorem r78 : R 6814189 7137773 := joinSeg r77 (seg c78)
private theorem r79 : R 6814189 7141869 := joinSeg r78 (seg c79)
private theorem r80 : R 6814189 7145965 := joinSeg r79 (seg c80)
private theorem r81 : R 6814189 7150061 := joinSeg r80 (seg c81)
private theorem r82 : R 6814189 7154157 := joinSeg r81 (seg c82)
private theorem r83 : R 6814189 7158253 := joinSeg r82 (seg c83)
private theorem r84 : R 6814189 7162349 := joinSeg r83 (seg c84)
private theorem r85 : R 6814189 7166445 := joinSeg r84 (seg c85)
private theorem r86 : R 6814189 7170541 := joinSeg r85 (seg c86)
private theorem r87 : R 6814189 7174637 := joinSeg r86 (seg c87)
private theorem r88 : R 6814189 7178733 := joinSeg r87 (seg c88)
private theorem r89 : R 6814189 7182829 := joinSeg r88 (seg c89)
private theorem r90 : R 6814189 7186925 := joinSeg r89 (seg c90)
private theorem r91 : R 6814189 7191021 := joinSeg r90 (seg c91)
private theorem r92 : R 6814189 7195117 := joinSeg r91 (seg c92)
private theorem r93 : R 6814189 7199213 := joinSeg r92 (seg c93)
private theorem r94 : R 6814189 7203309 := joinSeg r93 (seg c94)
private theorem r95 : R 6814189 7207405 := joinSeg r94 (seg c95)
private theorem r96 : R 6814189 7211501 := joinSeg r95 (seg c96)
private theorem r97 : R 6814189 7215597 := joinSeg r96 (seg c97)
private theorem r98 : R 6814189 7219693 := joinSeg r97 (seg c98)
private theorem r99 : R 6814189 7223789 := joinSeg r98 (seg c99)
private theorem r100 : R 6814189 7227885 := joinSeg r99 (seg c100)
private theorem r101 : R 6814189 7231981 := joinSeg r100 (seg c101)
private theorem r102 : R 6814189 7236077 := joinSeg r101 (seg c102)
private theorem r103 : R 6814189 7240173 := joinSeg r102 (seg c103)
private theorem r104 : R 6814189 7244269 := joinSeg r103 (seg c104)
private theorem r105 : R 6814189 7248365 := joinSeg r104 (seg c105)
private theorem r106 : R 6814189 7252461 := joinSeg r105 (seg c106)
private theorem r107 : R 6814189 7256557 := joinSeg r106 (seg c107)
private theorem r108 : R 6814189 7260653 := joinSeg r107 (seg c108)
private theorem r109 : R 6814189 7264749 := joinSeg r108 (seg c109)
private theorem r110 : R 6814189 7268845 := joinSeg r109 (seg c110)
private theorem r111 : R 6814189 7272941 := joinSeg r110 (seg c111)
private theorem r112 : R 6814189 7277037 := joinSeg r111 (seg c112)
private theorem r113 : R 6814189 7281133 := joinSeg r112 (seg c113)
private theorem r114 : R 6814189 7285229 := joinSeg r113 (seg c114)
private theorem r115 : R 6814189 7289325 := joinSeg r114 (seg c115)
private theorem r116 : R 6814189 7293421 := joinSeg r115 (seg c116)
private theorem r117 : R 6814189 7297517 := joinSeg r116 (seg c117)
private theorem r118 : R 6814189 7301613 := joinSeg r117 (seg c118)
private theorem r119 : R 6814189 7305709 := joinSeg r118 (seg c119)
private theorem r120 : R 6814189 7309805 := joinSeg r119 (seg c120)
private theorem r121 : R 6814189 7313901 := joinSeg r120 (seg c121)
private theorem r122 : R 6814189 7317997 := joinSeg r121 (seg c122)
private theorem r123 : R 6814189 7322093 := joinSeg r122 (seg c123)
private theorem r124 : R 6814189 7326189 := joinSeg r123 (seg c124)
private theorem r125 : R 6814189 7330285 := joinSeg r124 (seg c125)
private theorem r126 : R 6814189 7334381 := joinSeg r125 (seg c126)
private theorem r127 : R 6814189 7338477 := joinSeg r126 (seg c127)
private theorem r128 : R 6814189 7342573 := joinSeg r127 (seg c128)
private theorem r129 : R 6814189 7346669 := joinSeg r128 (seg c129)
private theorem r130 : R 6814189 7350765 := joinSeg r129 (seg c130)
private theorem r131 : R 6814189 7354861 := joinSeg r130 (seg c131)
private theorem r132 : R 6814189 7358957 := joinSeg r131 (seg c132)
private theorem r133 : R 6814189 7363053 := joinSeg r132 (seg c133)
private theorem r134 : R 6814189 7367149 := joinSeg r133 (seg c134)
private theorem r135 : R 6814189 7371245 := joinSeg r134 (seg c135)
private theorem r136 : R 6814189 7375341 := joinSeg r135 (seg c136)
private theorem r137 : R 6814189 7379437 := joinSeg r136 (seg c137)
private theorem r138 : R 6814189 7383533 := joinSeg r137 (seg c138)
private theorem r139 : R 6814189 7387629 := joinSeg r138 (seg c139)
private theorem r140 : R 6814189 7391725 := joinSeg r139 (seg c140)
private theorem r141 : R 6814189 7395821 := joinSeg r140 (seg c141)
private theorem r142 : R 6814189 7399917 := joinSeg r141 (seg c142)
private theorem r143 : R 6814189 7404013 := joinSeg r142 (seg c143)
private theorem r144 : R 6814189 7408109 := joinSeg r143 (seg c144)
private theorem r145 : R 6814189 7412205 := joinSeg r144 (seg c145)
private theorem r146 : R 6814189 7416301 := joinSeg r145 (seg c146)
private theorem r147 : R 6814189 7420397 := joinSeg r146 (seg c147)
private theorem r148 : R 6814189 7424493 := joinSeg r147 (seg c148)
private theorem r149 : R 6814189 7428589 := joinSeg r148 (seg c149)
private theorem r150 : R 6814189 7432685 := joinSeg r149 (seg c150)
private theorem r151 : R 6814189 7436781 := joinSeg r150 (seg c151)
private theorem r152 : R 6814189 7440877 := joinSeg r151 (seg c152)
private theorem r153 : R 6814189 7444973 := joinSeg r152 (seg c153)
private theorem r154 : R 6814189 7449069 := joinSeg r153 (seg c154)
private theorem r155 : R 6814189 7453165 := joinSeg r154 (seg c155)
private theorem r156 : R 6814189 7457261 := joinSeg r155 (seg c156)
private theorem r157 : R 6814189 7461357 := joinSeg r156 (seg c157)
private theorem r158 : R 6814189 7465453 := joinSeg r157 (seg c158)
private theorem r159 : R 6814189 7469549 := joinSeg r158 (seg c159)
private theorem r160 : R 6814189 7473645 := joinSeg r159 (seg c160)
private theorem r161 : R 6814189 7477741 := joinSeg r160 (seg c161)
private theorem r162 : R 6814189 7481837 := joinSeg r161 (seg c162)
private theorem r163 : R 6814189 7485933 := joinSeg r162 (seg c163)
private theorem r164 : R 6814189 7490029 := joinSeg r163 (seg c164)
private theorem r165 : R 6814189 7494125 := joinSeg r164 (seg c165)
private theorem r166 : R 6814189 7498221 := joinSeg r165 (seg c166)
private theorem r167 : R 6814189 7502317 := joinSeg r166 (seg c167)
private theorem r168 : R 6814189 7506413 := joinSeg r167 (seg c168)
private theorem r169 : R 6814189 7510509 := joinSeg r168 (seg c169)
private theorem r170 : R 6814189 7514605 := joinSeg r169 (seg c170)
private theorem r171 : R 6814189 7518701 := joinSeg r170 (seg c171)
private theorem r172 : R 6814189 7522797 := joinSeg r171 (seg c172)
private theorem r173 : R 6814189 7526893 := joinSeg r172 (seg c173)
private theorem r174 : R 6814189 7530989 := joinSeg r173 (seg c174)
private theorem r175 : R 6814189 7535085 := joinSeg r174 (seg c175)
private theorem r176 : R 6814189 7539181 := joinSeg r175 (seg c176)
private theorem r177 : R 6814189 7543277 := joinSeg r176 (seg c177)
private theorem r178 : R 6814189 7547373 := joinSeg r177 (seg c178)
private theorem r179 : R 6814189 7551469 := joinSeg r178 (seg c179)
private theorem r180 : R 6814189 7555565 := joinSeg r179 (seg c180)
private theorem r181 : R 6814189 7559661 := joinSeg r180 (seg c181)
private theorem r182 : R 6814189 7563757 := joinSeg r181 (seg c182)
private theorem r183 : R 6814189 7567853 := joinSeg r182 (seg c183)
private theorem r184 : R 6814189 7571949 := joinSeg r183 (seg c184)
private theorem r185 : R 6814189 7576045 := joinSeg r184 (seg c185)
private theorem r186 : R 6814189 7580141 := joinSeg r185 (seg c186)
private theorem r187 : R 6814189 7584237 := joinSeg r186 (seg c187)
private theorem r188 : R 6814189 7588333 := joinSeg r187 (seg c188)
private theorem r189 : R 6814189 7592429 := joinSeg r188 (seg c189)
private theorem r190 : R 6814189 7596525 := joinSeg r189 (seg c190)
private theorem r191 : R 6814189 7600621 := joinSeg r190 (seg c191)
private theorem r192 : R 6814189 7604717 := joinSeg r191 (seg c192)
private theorem r193 : R 6814189 7608813 := joinSeg r192 (seg c193)
private theorem r194 : R 6814189 7612909 := joinSeg r193 (seg c194)
private theorem r195 : R 6814189 7617005 := joinSeg r194 (seg c195)
private theorem r196 : R 6814189 7621101 := joinSeg r195 (seg c196)
private theorem r197 : R 6814189 7625197 := joinSeg r196 (seg c197)
private theorem r198 : R 6814189 7629293 := joinSeg r197 (seg c198)
private theorem r199 : R 6814189 7633389 := joinSeg r198 (seg c199)
private theorem r200 : R 6814189 7637485 := joinSeg r199 (seg c200)
private theorem r201 : R 6814189 7641581 := joinSeg r200 (seg c201)
private theorem r202 : R 6814189 7645677 := joinSeg r201 (seg c202)
private theorem r203 : R 6814189 7649773 := joinSeg r202 (seg c203)
private theorem r204 : R 6814189 7653869 := joinSeg r203 (seg c204)
private theorem r205 : R 6814189 7657965 := joinSeg r204 (seg c205)
private theorem r206 : R 6814189 7662061 := joinSeg r205 (seg c206)
private theorem r207 : R 6814189 7666157 := joinSeg r206 (seg c207)
private theorem r208 : R 6814189 7670253 := joinSeg r207 (seg c208)
private theorem r209 : R 6814189 7674349 := joinSeg r208 (seg c209)
private theorem r210 : R 6814189 7678445 := joinSeg r209 (seg c210)
private theorem r211 : R 6814189 7682541 := joinSeg r210 (seg c211)
private theorem r212 : R 6814189 7686637 := joinSeg r211 (seg c212)
private theorem r213 : R 6814189 7690733 := joinSeg r212 (seg c213)
private theorem r214 : R 6814189 7694829 := joinSeg r213 (seg c214)
private theorem r215 : R 6814189 7698925 := joinSeg r214 (seg c215)
private theorem r216 : R 6814189 7703021 := joinSeg r215 (seg c216)
private theorem r217 : R 6814189 7707117 := joinSeg r216 (seg c217)
private theorem r218 : R 6814189 7711213 := joinSeg r217 (seg c218)
private theorem r219 : R 6814189 7715309 := joinSeg r218 (seg c219)
private theorem r220 : R 6814189 7719405 := joinSeg r219 (seg c220)
private theorem r221 : R 6814189 7723501 := joinSeg r220 (seg c221)
private theorem r222 : R 6814189 7727597 := joinSeg r221 (seg c222)
private theorem r223 : R 6814189 7731693 := joinSeg r222 (seg c223)
private theorem r224 : R 6814189 7735789 := joinSeg r223 (seg c224)
private theorem r225 : R 6814189 7739885 := joinSeg r224 (seg c225)
private theorem r226 : R 6814189 7743981 := joinSeg r225 (seg c226)
private theorem r227 : R 6814189 7748077 := joinSeg r226 (seg c227)
private theorem r228 : R 6814189 7752173 := joinSeg r227 (seg c228)
private theorem r229 : R 6814189 7756269 := joinSeg r228 (seg c229)
private theorem r230 : R 6814189 7760365 := joinSeg r229 (seg c230)
private theorem r231 : R 6814189 7764461 := joinSeg r230 (seg c231)
private theorem r232 : R 6814189 7768557 := joinSeg r231 (seg c232)
private theorem r233 : R 6814189 7772653 := joinSeg r232 (seg c233)
private theorem r234 : R 6814189 7776749 := joinSeg r233 (seg c234)
private theorem r235 : R 6814189 7780845 := joinSeg r234 (seg c235)
private theorem r236 : R 6814189 7784941 := joinSeg r235 (seg c236)
private theorem r237 : R 6814189 7789037 := joinSeg r236 (seg c237)
private theorem r238 : R 6814189 7793133 := joinSeg r237 (seg c238)
private theorem r239 : R 6814189 7797229 := joinSeg r238 (seg c239)
private theorem r240 : R 6814189 7801325 := joinSeg r239 (seg c240)
private theorem r241 : R 6814189 7805421 := joinSeg r240 (seg c241)
private theorem r242 : R 6814189 7809517 := joinSeg r241 (seg c242)
private theorem r243 : R 6814189 7813613 := joinSeg r242 (seg c243)
private theorem r244 : R 6814189 7817709 := joinSeg r243 (seg c244)
private theorem r245 : R 6814189 7821805 := joinSeg r244 (seg c245)
private theorem r246 : R 6814189 7825901 := joinSeg r245 (seg c246)
private theorem r247 : R 6814189 7829997 := joinSeg r246 (seg c247)
private theorem r248 : R 6814189 7834093 := joinSeg r247 (seg c248)
private theorem r249 : R 6814189 7838189 := joinSeg r248 (seg c249)
private theorem r250 : R 6814189 7842285 := joinSeg r249 (seg c250)
private theorem r251 : R 6814189 7846381 := joinSeg r250 (seg c251)
private theorem r252 : R 6814189 7850477 := joinSeg r251 (seg c252)
private theorem r253 : R 6814189 7854573 := joinSeg r252 (seg c253)
private theorem r254 : R 6814189 7858669 := joinSeg r253 (seg c254)
private theorem r255 : R 6814189 7862765 := joinSeg r254 (seg c255)
private theorem r256 : R 6814189 7866861 := joinSeg r255 (seg c256)
private theorem r257 : R 6814189 7870957 := joinSeg r256 (seg c257)
private theorem r258 : R 6814189 7875053 := joinSeg r257 (seg c258)
private theorem r259 : R 6814189 7879149 := joinSeg r258 (seg c259)
private theorem r260 : R 6814189 7883245 := joinSeg r259 (seg c260)
private theorem r261 : R 6814189 7887341 := joinSeg r260 (seg c261)
private theorem r262 : R 6814189 7891437 := joinSeg r261 (seg c262)
private theorem r263 : R 6814189 7895533 := joinSeg r262 (seg c263)
private theorem r264 : R 6814189 7899629 := joinSeg r263 (seg c264)
private theorem r265 : R 6814189 7903725 := joinSeg r264 (seg c265)
private theorem r266 : R 6814189 7907821 := joinSeg r265 (seg c266)
private theorem r267 : R 6814189 7911917 := joinSeg r266 (seg c267)
private theorem r268 : R 6814189 7916013 := joinSeg r267 (seg c268)
private theorem r269 : R 6814189 7920109 := joinSeg r268 (seg c269)
private theorem r270 : R 6814189 7924205 := joinSeg r269 (seg c270)
private theorem r271 : R 6814189 7928301 := joinSeg r270 (seg c271)
private theorem r272 : R 6814189 7932397 := joinSeg r271 (seg c272)
private theorem r273 : R 6814189 7936493 := joinSeg r272 (seg c273)
private theorem r274 : R 6814189 7940589 := joinSeg r273 (seg c274)
private theorem r275 : R 6814189 7944685 := joinSeg r274 (seg c275)
private theorem r276 : R 6814189 7948781 := joinSeg r275 (seg c276)
private theorem r277 : R 6814189 7952877 := joinSeg r276 (seg c277)
private theorem r278 : R 6814189 7956973 := joinSeg r277 (seg c278)
private theorem r279 : R 6814189 7961069 := joinSeg r278 (seg c279)
private theorem r280 : R 6814189 7965165 := joinSeg r279 (seg c280)
private theorem r281 : R 6814189 7969261 := joinSeg r280 (seg c281)
private theorem r282 : R 6814189 7973357 := joinSeg r281 (seg c282)
private theorem r283 : R 6814189 7977453 := joinSeg r282 (seg c283)
private theorem r284 : R 6814189 7981549 := joinSeg r283 (seg c284)
private theorem r285 : R 6814189 7985645 := joinSeg r284 (seg c285)
private theorem r286 : R 6814189 7989741 := joinSeg r285 (seg c286)
private theorem r287 : R 6814189 7993837 := joinSeg r286 (seg c287)
private theorem r288 : R 6814189 7997933 := joinSeg r287 (seg c288)
private theorem r289 : R 6814189 8002029 := joinSeg r288 (seg c289)
private theorem r290 : R 6814189 8006125 := joinSeg r289 (seg c290)
private theorem r291 : R 6814189 8010221 := joinSeg r290 (seg c291)
private theorem r292 : R 6814189 8014317 := joinSeg r291 (seg c292)
private theorem r293 : R 6814189 8018413 := joinSeg r292 (seg c293)
private theorem r294 : R 6814189 8022509 := joinSeg r293 (seg c294)
private theorem r295 : R 6814189 8026605 := joinSeg r294 (seg c295)
private theorem r296 : R 6814189 8030701 := joinSeg r295 (seg c296)
private theorem r297 : R 6814189 8034797 := joinSeg r296 (seg c297)
private theorem r298 : R 6814189 8038893 := joinSeg r297 (seg c298)
private theorem r299 : R 6814189 8042989 := joinSeg r298 (seg c299)
private theorem r300 : R 6814189 8047085 := joinSeg r299 (seg c300)
private theorem r301 : R 6814189 8051181 := joinSeg r300 (seg c301)
private theorem r302 : R 6814189 8055277 := joinSeg r301 (seg c302)
private theorem r303 : R 6814189 8059373 := joinSeg r302 (seg c303)
private theorem r304 : R 6814189 8063469 := joinSeg r303 (seg c304)
private theorem r305 : R 6814189 8067565 := joinSeg r304 (seg c305)
private theorem r306 : R 6814189 8071661 := joinSeg r305 (seg c306)
private theorem r307 : R 6814189 8075757 := joinSeg r306 (seg c307)
private theorem r308 : R 6814189 8079853 := joinSeg r307 (seg c308)
private theorem r309 : R 6814189 8083949 := joinSeg r308 (seg c309)
private theorem r310 : R 6814189 8088045 := joinSeg r309 (seg c310)
private theorem r311 : R 6814189 8092141 := joinSeg r310 (seg c311)
private theorem r312 : R 6814189 8096237 := joinSeg r311 (seg c312)
private theorem r313 : R 6814189 8100333 := joinSeg r312 (seg c313)
private theorem r314 : R 6814189 8104429 := joinSeg r313 (seg c314)
private theorem r315 : R 6814189 8108525 := joinSeg r314 (seg c315)
private theorem r316 : R 6814189 8112621 := joinSeg r315 (seg c316)
private theorem r317 : R 6814189 8116717 := joinSeg r316 (seg c317)
private theorem r318 : R 6814189 8120813 := joinSeg r317 (seg c318)
private theorem r319 : R 6814189 8124909 := joinSeg r318 (seg c319)
private theorem r320 : R 6814189 8129005 := joinSeg r319 (seg c320)
private theorem r321 : R 6814189 8133101 := joinSeg r320 (seg c321)
private theorem r322 : R 6814189 8137197 := joinSeg r321 (seg c322)
private theorem r323 : R 6814189 8141293 := joinSeg r322 (seg c323)
private theorem r324 : R 6814189 8145389 := joinSeg r323 (seg c324)
private theorem r325 : R 6814189 8149485 := joinSeg r324 (seg c325)
private theorem r326 : R 6814189 8153581 := joinSeg r325 (seg c326)
private theorem r327 : R 6814189 8157677 := joinSeg r326 (seg c327)
private theorem r328 : R 6814189 8161773 := joinSeg r327 (seg c328)
private theorem r329 : R 6814189 8165869 := joinSeg r328 (seg c329)
private theorem r330 : R 6814189 8169965 := joinSeg r329 (seg c330)
private theorem r331 : R 6814189 8174061 := joinSeg r330 (seg c331)
private theorem r332 : R 6814189 8178157 := joinSeg r331 (seg c332)
private theorem r333 : R 6814189 8182253 := joinSeg r332 (seg c333)
private theorem r334 : R 6814189 8186349 := joinSeg r333 (seg c334)
private theorem r335 : R 6814189 8190445 := joinSeg r334 (seg c335)
private theorem r336 : R 6814189 8194541 := joinSeg r335 (seg c336)
private theorem r337 : R 6814189 8198637 := joinSeg r336 (seg c337)
private theorem r338 : R 6814189 8202733 := joinSeg r337 (seg c338)
private theorem r339 : R 6814189 8206829 := joinSeg r338 (seg c339)
private theorem r340 : R 6814189 8210925 := joinSeg r339 (seg c340)
private theorem r341 : R 6814189 8215021 := joinSeg r340 (seg c341)
private theorem r342 : R 6814189 8219117 := joinSeg r341 (seg c342)
private theorem r343 : R 6814189 8223213 := joinSeg r342 (seg c343)
private theorem r344 : R 6814189 8227309 := joinSeg r343 (seg c344)
private theorem r345 : R 6814189 8231405 := joinSeg r344 (seg c345)
private theorem r346 : R 6814189 8235501 := joinSeg r345 (seg c346)
private theorem r347 : R 6814189 8239597 := joinSeg r346 (seg c347)
private theorem r348 : R 6814189 8243693 := joinSeg r347 (seg c348)
private theorem r349 : R 6814189 8247789 := joinSeg r348 (seg c349)
private theorem r350 : R 6814189 8251885 := joinSeg r349 (seg c350)
private theorem r351 : R 6814189 8255981 := joinSeg r350 (seg c351)
private theorem r352 : R 6814189 8260077 := joinSeg r351 (seg c352)
private theorem r353 : R 6814189 8264173 := joinSeg r352 (seg c353)
private theorem r354 : R 6814189 8268269 := joinSeg r353 (seg c354)
private theorem r355 : R 6814189 8272365 := joinSeg r354 (seg c355)
private theorem r356 : R 6814189 8276461 := joinSeg r355 (seg c356)
private theorem r357 : R 6814189 8280557 := joinSeg r356 (seg c357)
private theorem r358 : R 6814189 8284653 := joinSeg r357 (seg c358)
private theorem r359 : R 6814189 8288749 := joinSeg r358 (seg c359)
private theorem r360 : R 6814189 8292845 := joinSeg r359 (seg c360)
private theorem r361 : R 6814189 8296941 := joinSeg r360 (seg c361)
private theorem r362 : R 6814189 8301037 := joinSeg r361 (seg c362)
private theorem r363 : R 6814189 8305133 := joinSeg r362 (seg c363)
private theorem r364 : R 6814189 8309229 := joinSeg r363 (seg c364)
private theorem r365 : R 6814189 8313325 := joinSeg r364 (seg c365)
private theorem r366 : R 6814189 8317421 := joinSeg r365 (seg c366)
private theorem r367 : R 6814189 8321517 := joinSeg r366 (seg c367)
private theorem r368 : R 6814189 8325613 := joinSeg r367 (seg c368)
private theorem r369 : R 6814189 8329709 := joinSeg r368 (seg c369)
private theorem r370 : R 6814189 8333805 := joinSeg r369 (seg c370)
private theorem r371 : R 6814189 8337901 := joinSeg r370 (seg c371)
private theorem r372 : R 6814189 8341997 := joinSeg r371 (seg c372)
private theorem r373 : R 6814189 8346093 := joinSeg r372 (seg c373)
private theorem r374 : R 6814189 8350189 := joinSeg r373 (seg c374)
private theorem r375 : R 6814189 8354285 := joinSeg r374 (seg c375)
private theorem r376 : R 6814189 8358381 := joinSeg r375 (seg c376)
private theorem r377 : R 6814189 8362477 := joinSeg r376 (seg c377)
private theorem r378 : R 6814189 8366573 := joinSeg r377 (seg c378)
private theorem r379 : R 6814189 8370669 := joinSeg r378 (seg c379)
private theorem r380 : R 6814189 8374765 := joinSeg r379 (seg c380)
private theorem r381 : R 6814189 8378861 := joinSeg r380 (seg c381)
private theorem r382 : R 6814189 8382957 := joinSeg r381 (seg c382)
private theorem r383 : R 6814189 8387053 := joinSeg r382 (seg c383)
private theorem r384 : R 6814189 8391149 := joinSeg r383 (seg c384)
private theorem r385 : R 6814189 8395245 := joinSeg r384 (seg c385)
private theorem r386 : R 6814189 8399341 := joinSeg r385 (seg c386)
private theorem r387 : R 6814189 8403437 := joinSeg r386 (seg c387)
private theorem r388 : R 6814189 8407533 := joinSeg r387 (seg c388)
private theorem r389 : R 6814189 8411629 := joinSeg r388 (seg c389)
private theorem r390 : R 6814189 8415725 := joinSeg r389 (seg c390)
private theorem r391 : R 6814189 8419821 := joinSeg r390 (seg c391)
private theorem r392 : R 6814189 8423917 := joinSeg r391 (seg c392)
private theorem r393 : R 6814189 8428013 := joinSeg r392 (seg c393)
private theorem r394 : R 6814189 8432109 := joinSeg r393 (seg c394)
private theorem r395 : R 6814189 8436205 := joinSeg r394 (seg c395)
private theorem r396 : R 6814189 8440301 := joinSeg r395 (seg c396)
private theorem r397 : R 6814189 8444397 := joinSeg r396 (seg c397)
private theorem r398 : R 6814189 8448493 := joinSeg r397 (seg c398)
private theorem r399 : R 6814189 8452589 := joinSeg r398 (seg c399)
private theorem r400 : R 6814189 8456685 := joinSeg r399 (seg c400)
private theorem r401 : R 6814189 8460781 := joinSeg r400 (seg c401)
private theorem r402 : R 6814189 8464877 := joinSeg r401 (seg c402)
private theorem r403 : R 6814189 8468973 := joinSeg r402 (seg c403)
private theorem r404 : R 6814189 8473069 := joinSeg r403 (seg c404)
private theorem r405 : R 6814189 8477165 := joinSeg r404 (seg c405)
private theorem r406 : R 6814189 8481261 := joinSeg r405 (seg c406)
private theorem r407 : R 6814189 8485357 := joinSeg r406 (seg c407)
private theorem r408 : R 6814189 8489453 := joinSeg r407 (seg c408)
private theorem r409 : R 6814189 8493549 := joinSeg r408 (seg c409)
private theorem r410 : R 6814189 8497645 := joinSeg r409 (seg c410)
private theorem r411 : R 6814189 8501741 := joinSeg r410 (seg c411)
private theorem r412 : R 6814189 8505837 := joinSeg r411 (seg c412)
private theorem r413 : R 6814189 8509933 := joinSeg r412 (seg c413)
private theorem r414 : R 6814189 8514029 := joinSeg r413 (seg c414)
private theorem r415 : R 6814189 8518125 := joinSeg r414 (seg c415)
private theorem r416 : R 6814189 8522221 := joinSeg r415 (seg c416)
private theorem r417 : R 6814189 8526317 := joinSeg r416 (seg c417)
private theorem r418 : R 6814189 8530413 := joinSeg r417 (seg c418)
private theorem r419 : R 6814189 8534509 := joinSeg r418 (seg c419)
private theorem r420 : R 6814189 8538605 := joinSeg r419 (seg c420)
private theorem r421 : R 6814189 8542701 := joinSeg r420 (seg c421)
private theorem r422 : R 6814189 8546797 := joinSeg r421 (seg c422)
private theorem r423 : R 6814189 8550893 := joinSeg r422 (seg c423)
private theorem r424 : R 6814189 8554989 := joinSeg r423 (seg c424)
private theorem r425 : R 6814189 8559085 := joinSeg r424 (seg c425)
private theorem r426 : R 6814189 8563181 := joinSeg r425 (seg c426)
private theorem r427 : R 6814189 8567277 := joinSeg r426 (seg c427)
private theorem r428 : R 6814189 8571373 := joinSeg r427 (seg c428)
private theorem r429 : R 6814189 8575469 := joinSeg r428 (seg c429)
private theorem r430 : R 6814189 8579565 := joinSeg r429 (seg c430)
private theorem r431 : R 6814189 8583661 := joinSeg r430 (seg c431)
private theorem r432 : R 6814189 8587757 := joinSeg r431 (seg c432)
private theorem r433 : R 6814189 8591853 := joinSeg r432 (seg c433)
private theorem r434 : R 6814189 8595949 := joinSeg r433 (seg c434)
private theorem r435 : R 6814189 8600045 := joinSeg r434 (seg c435)
private theorem r436 : R 6814189 8604141 := joinSeg r435 (seg c436)
private theorem r437 : R 6814189 8608237 := joinSeg r436 (seg c437)
private theorem r438 : R 6814189 8612333 := joinSeg r437 (seg c438)
private theorem r439 : R 6814189 8616429 := joinSeg r438 (seg c439)
private theorem r440 : R 6814189 8620525 := joinSeg r439 (seg c440)
private theorem r441 : R 6814189 8624621 := joinSeg r440 (seg c441)
private theorem r442 : R 6814189 8628717 := joinSeg r441 (seg c442)
private theorem r443 : R 6814189 8632813 := joinSeg r442 (seg c443)
private theorem r444 : R 6814189 8636909 := joinSeg r443 (seg c444)
private theorem r445 : R 6814189 8641005 := joinSeg r444 (seg c445)
private theorem r446 : R 6814189 8645101 := joinSeg r445 (seg c446)
private theorem r447 : R 6814189 8649197 := joinSeg r446 (seg c447)
private theorem r448 : R 6814189 8653293 := joinSeg r447 (seg c448)
private theorem r449 : R 6814189 8657389 := joinSeg r448 (seg c449)
private theorem r450 : R 6814189 8661485 := joinSeg r449 (seg c450)
private theorem r451 : R 6814189 8665581 := joinSeg r450 (seg c451)
private theorem r452 : R 6814189 8669677 := joinSeg r451 (seg c452)
private theorem r453 : R 6814189 8673773 := joinSeg r452 (seg c453)
private theorem r454 : R 6814189 8677869 := joinSeg r453 (seg c454)
private theorem r455 : R 6814189 8681965 := joinSeg r454 (seg c455)
private theorem r456 : R 6814189 8686061 := joinSeg r455 (seg c456)
private theorem r457 : R 6814189 8690157 := joinSeg r456 (seg c457)
private theorem r458 : R 6814189 8694253 := joinSeg r457 (seg c458)
private theorem r459 : R 6814189 8698349 := joinSeg r458 (seg c459)
private theorem r460 : R 6814189 8702445 := joinSeg r459 (seg c460)
private theorem r461 : R 6814189 8706541 := joinSeg r460 (seg c461)
private theorem r462 : R 6814189 8710637 := joinSeg r461 (seg c462)
private theorem r463 : R 6814189 8714733 := joinSeg r462 (seg c463)
private theorem r464 : R 6814189 8718829 := joinSeg r463 (seg c464)
private theorem r465 : R 6814189 8722925 := joinSeg r464 (seg c465)
private theorem r466 : R 6814189 8727021 := joinSeg r465 (seg c466)
private theorem r467 : R 6814189 8731117 := joinSeg r466 (seg c467)
private theorem r468 : R 6814189 8735213 := joinSeg r467 (seg c468)
private theorem r469 : R 6814189 8739309 := joinSeg r468 (seg c469)
private theorem r470 : R 6814189 8743405 := joinSeg r469 (seg c470)
private theorem r471 : R 6814189 8747501 := joinSeg r470 (seg c471)
private theorem r472 : R 6814189 8751597 := joinSeg r471 (seg c472)
private theorem r473 : R 6814189 8755693 := joinSeg r472 (seg c473)
private theorem r474 : R 6814189 8759789 := joinSeg r473 (seg c474)
private theorem r475 : R 6814189 8763885 := joinSeg r474 (seg c475)
private theorem r476 : R 6814189 8767981 := joinSeg r475 (seg c476)
private theorem r477 : R 6814189 8772077 := joinSeg r476 (seg c477)
private theorem r478 : R 6814189 8776173 := joinSeg r477 (seg c478)
private theorem r479 : R 6814189 8780269 := joinSeg r478 (seg c479)
private theorem r480 : R 6814189 8784365 := joinSeg r479 (seg c480)
private theorem r481 : R 6814189 8788461 := joinSeg r480 (seg c481)
private theorem r482 : R 6814189 8792557 := joinSeg r481 (seg c482)
private theorem r483 : R 6814189 8796653 := joinSeg r482 (seg c483)
private theorem r484 : R 6814189 8800749 := joinSeg r483 (seg c484)
private theorem r485 : R 6814189 8804845 := joinSeg r484 (seg c485)
private theorem r486 : R 6814189 8808941 := joinSeg r485 (seg c486)
private theorem r487 : R 6814189 8813037 := joinSeg r486 (seg c487)
private theorem r488 : R 6814189 8817133 := joinSeg r487 (seg c488)
private theorem r489 : R 6814189 8821229 := joinSeg r488 (seg c489)
private theorem r490 : R 6814189 8825325 := joinSeg r489 (seg c490)
private theorem r491 : R 6814189 8829421 := joinSeg r490 (seg c491)
private theorem r492 : R 6814189 8833517 := joinSeg r491 (seg c492)
private theorem r493 : R 6814189 8837613 := joinSeg r492 (seg c493)
private theorem r494 : R 6814189 8841709 := joinSeg r493 (seg c494)
private theorem r495 : R 6814189 8845805 := joinSeg r494 (seg c495)
private theorem r496 : R 6814189 8849901 := joinSeg r495 (seg c496)
private theorem r497 : R 6814189 8853997 := joinSeg r496 (seg c497)
private theorem r498 : R 6814189 8858093 := joinSeg r497 (seg c498)
private theorem r499 : R 6814189 8862189 := joinSeg r498 (seg c499)
private theorem r500 : R 6814189 8866285 := joinSeg r499 (seg c500)
private theorem r501 : R 6814189 8870381 := joinSeg r500 (seg c501)
private theorem r502 : R 6814189 8874477 := joinSeg r501 (seg c502)
private theorem r503 : R 6814189 8878573 := joinSeg r502 (seg c503)
private theorem r504 : R 6814189 8882669 := joinSeg r503 (seg c504)
private theorem r505 : R 6814189 8886765 := joinSeg r504 (seg c505)
private theorem r506 : R 6814189 8890861 := joinSeg r505 (seg c506)
private theorem r507 : R 6814189 8894957 := joinSeg r506 (seg c507)
private theorem r508 : R 6814189 8899053 := joinSeg r507 (seg c508)
private theorem r509 : R 6814189 8903149 := joinSeg r508 (seg c509)
private theorem r510 : R 6814189 8907245 := joinSeg r509 (seg c510)
private theorem r511 : R 6814189 8911341 := joinSeg r510 (seg c511)
private theorem r512 : R 6814189 8915437 := joinSeg r511 (seg c512)
private theorem r513 : R 6814189 8919533 := joinSeg r512 (seg c513)
private theorem r514 : R 6814189 8923629 := joinSeg r513 (seg c514)
private theorem r515 : R 6814189 8927725 := joinSeg r514 (seg c515)
private theorem r516 : R 6814189 8931821 := joinSeg r515 (seg c516)
private theorem r517 : R 6814189 8935917 := joinSeg r516 (seg c517)
private theorem r518 : R 6814189 8940013 := joinSeg r517 (seg c518)
private theorem r519 : R 6814189 8944109 := joinSeg r518 (seg c519)
private theorem r520 : R 6814189 8948205 := joinSeg r519 (seg c520)
private theorem r521 : R 6814189 8952301 := joinSeg r520 (seg c521)
private theorem r522 : R 6814189 8956397 := joinSeg r521 (seg c522)
private theorem r523 : R 6814189 8960493 := joinSeg r522 (seg c523)
private theorem r524 : R 6814189 8964589 := joinSeg r523 (seg c524)
private theorem r525 : R 6814189 8968685 := joinSeg r524 (seg c525)
private theorem r526 : R 6814189 8972781 := joinSeg r525 (seg c526)
private theorem r527 : R 6814189 8976877 := joinSeg r526 (seg c527)
private theorem r528 : R 6814189 8980973 := joinSeg r527 (seg c528)
private theorem r529 : R 6814189 8985069 := joinSeg r528 (seg c529)
private theorem r530 : R 6814189 8989165 := joinSeg r529 (seg c530)
private theorem r531 : R 6814189 8993261 := joinSeg r530 (seg c531)
private theorem r532 : R 6814189 8997357 := joinSeg r531 (seg c532)
private theorem r533 : R 6814189 9001453 := joinSeg r532 (seg c533)
private theorem r534 : R 6814189 9005549 := joinSeg r533 (seg c534)
private theorem r535 : R 6814189 9009645 := joinSeg r534 (seg c535)
private theorem r536 : R 6814189 9013741 := joinSeg r535 (seg c536)
private theorem r537 : R 6814189 9017837 := joinSeg r536 (seg c537)
private theorem r538 : R 6814189 9021933 := joinSeg r537 (seg c538)
private theorem r539 : R 6814189 9026029 := joinSeg r538 (seg c539)
private theorem r540 : R 6814189 9030125 := joinSeg r539 (seg c540)
private theorem r541 : R 6814189 9034221 := joinSeg r540 (seg c541)
private theorem r542 : R 6814189 9038317 := joinSeg r541 (seg c542)
private theorem r543 : R 6814189 9042413 := joinSeg r542 (seg c543)
private theorem r544 : R 6814189 9046509 := joinSeg r543 (seg c544)
private theorem r545 : R 6814189 9050605 := joinSeg r544 (seg c545)
private theorem r546 : R 6814189 9054701 := joinSeg r545 (seg c546)
private theorem r547 : R 6814189 9058797 := joinSeg r546 (seg c547)
private theorem r548 : R 6814189 9062893 := joinSeg r547 (seg c548)
private theorem r549 : R 6814189 9066989 := joinSeg r548 (seg c549)
private theorem r550 : R 6814189 9071085 := joinSeg r549 (seg c550)
private theorem r551 : R 6814189 9075181 := joinSeg r550 (seg c551)
private theorem r552 : R 6814189 9079277 := joinSeg r551 (seg c552)
private theorem r553 : R 6814189 9083373 := joinSeg r552 (seg c553)
private theorem r554 : R 6814189 9087469 := joinSeg r553 (seg c554)
private theorem r555 : R 6814189 9091565 := joinSeg r554 (seg c555)
private theorem r556 : R 6814189 9095661 := joinSeg r555 (seg c556)
private theorem r557 : R 6814189 9099757 := joinSeg r556 (seg c557)
private theorem r558 : R 6814189 9103853 := joinSeg r557 (seg c558)
private theorem r559 : R 6814189 9107949 := joinSeg r558 (seg c559)
private theorem r560 : R 6814189 9112045 := joinSeg r559 (seg c560)
private theorem r561 : R 6814189 9116141 := joinSeg r560 (seg c561)
private theorem r562 : R 6814189 9120237 := joinSeg r561 (seg c562)
private theorem r563 : R 6814189 9124333 := joinSeg r562 (seg c563)
private theorem r564 : R 6814189 9128429 := joinSeg r563 (seg c564)
private theorem r565 : R 6814189 9132525 := joinSeg r564 (seg c565)
private theorem r566 : R 6814189 9136621 := joinSeg r565 (seg c566)
private theorem r567 : R 6814189 9140717 := joinSeg r566 (seg c567)
private theorem r568 : R 6814189 9144813 := joinSeg r567 (seg c568)
private theorem r569 : R 6814189 9148909 := joinSeg r568 (seg c569)
private theorem r570 : R 6814189 9153005 := joinSeg r569 (seg c570)
private theorem r571 : R 6814189 9157101 := joinSeg r570 (seg c571)

theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1.H3 :=
  fun i lo hi => r571 i lo (by omega)
