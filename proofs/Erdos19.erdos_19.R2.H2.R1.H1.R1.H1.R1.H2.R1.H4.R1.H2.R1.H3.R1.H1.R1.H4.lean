import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Kernel check of certificate rows 3072 through 5105. -/
namespace E19FramePairsH4
open E19FramePairs
open private checkRange cert from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3072_96 : checkRange cert 3072 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3168_96 : checkRange cert 3168 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3264_96 : checkRange cert 3264 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3360_96 : checkRange cert 3360 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3456_96 : checkRange cert 3456 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3552_96 : checkRange cert 3552 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3648_96 : checkRange cert 3648 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3744_96 : checkRange cert 3744 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3840_96 : checkRange cert 3840 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_3936_96 : checkRange cert 3936 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4032_96 : checkRange cert 4032 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4128_96 : checkRange cert 4128 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4224_96 : checkRange cert 4224 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4320_96 : checkRange cert 4320 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4416_96 : checkRange cert 4416 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4512_96 : checkRange cert 4512 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4608_96 : checkRange cert 4608 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4704_96 : checkRange cert 4704 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4800_96 : checkRange cert 4800 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4896_96 : checkRange cert 4896 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_4992_96 : checkRange cert 4992 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_5088_18 : checkRange cert 5088 18 = true := by decide +kernel

theorem checked_range : checkRange cert 3072 2034 = true := by
  have h := c_3072_96
  have h : checkRange cert 3072 192 = true := checkRange_add rfl rfl h c_3168_96
  have h : checkRange cert 3072 288 = true := checkRange_add rfl rfl h c_3264_96
  have h : checkRange cert 3072 384 = true := checkRange_add rfl rfl h c_3360_96
  have h : checkRange cert 3072 480 = true := checkRange_add rfl rfl h c_3456_96
  have h : checkRange cert 3072 576 = true := checkRange_add rfl rfl h c_3552_96
  have h : checkRange cert 3072 672 = true := checkRange_add rfl rfl h c_3648_96
  have h : checkRange cert 3072 768 = true := checkRange_add rfl rfl h c_3744_96
  have h : checkRange cert 3072 864 = true := checkRange_add rfl rfl h c_3840_96
  have h : checkRange cert 3072 960 = true := checkRange_add rfl rfl h c_3936_96
  have h : checkRange cert 3072 1056 = true := checkRange_add rfl rfl h c_4032_96
  have h : checkRange cert 3072 1152 = true := checkRange_add rfl rfl h c_4128_96
  have h : checkRange cert 3072 1248 = true := checkRange_add rfl rfl h c_4224_96
  have h : checkRange cert 3072 1344 = true := checkRange_add rfl rfl h c_4320_96
  have h : checkRange cert 3072 1440 = true := checkRange_add rfl rfl h c_4416_96
  have h : checkRange cert 3072 1536 = true := checkRange_add rfl rfl h c_4512_96
  have h : checkRange cert 3072 1632 = true := checkRange_add rfl rfl h c_4608_96
  have h : checkRange cert 3072 1728 = true := checkRange_add rfl rfl h c_4704_96
  have h : checkRange cert 3072 1824 = true := checkRange_add rfl rfl h c_4800_96
  have h : checkRange cert 3072 1920 = true := checkRange_add rfl rfl h c_4896_96
  have h : checkRange cert 3072 2016 = true := checkRange_add rfl rfl h c_4992_96
  have h : checkRange cert 3072 2034 = true := checkRange_add rfl rfl h c_5088_18
  exact h

end E19FramePairsH4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 :=
  E19FramePairsH4.checked_range
