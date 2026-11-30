import SieveFiniteBlocks
import Mathlib.Data.Nat.ModEq

/-! A growth bound without an upper bound on the jump exponents. -/
namespace Erdos1052.PrimeChainGrowth
open SieveFiniteBlocks
def move (p h v : ℕ) := (2^h*v+(p-1))%p
def pen (v : ℕ) : ℕ := (35075244540825487199564931045268460956924330403752829795666639478669647908005308441074894632321296036077972996271386576883558867923502704691219879278886791584 >>> (5*v))%32
def level (v : ℕ) : ℕ := (27165923755494196065936291533130187263779291896424492442186982876426721085604338965985856872880 >>> (3*v))%8

private def localFact (v h : ℕ) : Prop :=
  let y := move 105 h v
  v.Coprime 105 → y.Coprime 105 → 2≤h →
    13+pen v ≤ 3*h+pen y ∧
    (13+pen v = 3*h+pen y →
      level y<level v ∨ (v=73 ∧ h=7 ∧ y=103) ∨
      (v=103 ∧ h=3 ∧ y=88) ∨ (v=88 ∧ h=3 ∧ y=73))
private instance (v h : ℕ) : Decidable (localFact v h) := by unfold localFact; infer_instance
private theorem small : ∀ (v : Fin 105) (h : Fin 13), localFact v.val h.val := by decide
private theorem penBound : ∀ v : Fin 105, pen v.val ≤ 23 := by decide

/-- The distance to the zero residue when traversing the critical triangle. -/
def clock (v u : ℕ) : ℕ :=
  if v=73 then 3*((3815*u)%8191) else
  if v=103 then 3*((6621*u+6620)%8191)+2 else
  if v=88 then 3*((5947*u+4376)%8191)+1 else 0

private def ticks (u : ℕ) : Prop :=
  (u≠0 → clock 103 (move 8191 7 u)<clock 73 u) ∧
  clock 88 (move 8191 3 u)<clock 103 u ∧ clock 73 (move 8191 3 u)<clock 88 u
private instance (u : ℕ) : Decidable (ticks u) := by unfold ticks; infer_instance
private theorem block0_63 : Block ticks 0 63 := by unfold Block; decide
private theorem block63_64 : Block ticks 63 64 := by unfold Block; decide
private theorem block0_127 : Block ticks 0 127 := join (n := 63) (m := 64) block0_63 block63_64
private theorem block127_64 : Block ticks 127 64 := by unfold Block; decide
private theorem block191_64 : Block ticks 191 64 := by unfold Block; decide
private theorem block127_128 : Block ticks 127 128 := join (n := 64) (m := 64) block127_64 block191_64
private theorem block0_255 : Block ticks 0 255 := join (n := 127) (m := 128) block0_127 block127_128
private theorem block255_64 : Block ticks 255 64 := by unfold Block; decide
private theorem block319_64 : Block ticks 319 64 := by unfold Block; decide
private theorem block255_128 : Block ticks 255 128 := join (n := 64) (m := 64) block255_64 block319_64
private theorem block383_64 : Block ticks 383 64 := by unfold Block; decide
private theorem block447_64 : Block ticks 447 64 := by unfold Block; decide
private theorem block383_128 : Block ticks 383 128 := join (n := 64) (m := 64) block383_64 block447_64
private theorem block255_256 : Block ticks 255 256 := join (n := 128) (m := 128) block255_128 block383_128
private theorem block0_511 : Block ticks 0 511 := join (n := 255) (m := 256) block0_255 block255_256
private theorem block511_64 : Block ticks 511 64 := by unfold Block; decide
private theorem block575_64 : Block ticks 575 64 := by unfold Block; decide
private theorem block511_128 : Block ticks 511 128 := join (n := 64) (m := 64) block511_64 block575_64
private theorem block639_64 : Block ticks 639 64 := by unfold Block; decide
private theorem block703_64 : Block ticks 703 64 := by unfold Block; decide
private theorem block639_128 : Block ticks 639 128 := join (n := 64) (m := 64) block639_64 block703_64
private theorem block511_256 : Block ticks 511 256 := join (n := 128) (m := 128) block511_128 block639_128
private theorem block767_64 : Block ticks 767 64 := by unfold Block; decide
private theorem block831_64 : Block ticks 831 64 := by unfold Block; decide
private theorem block767_128 : Block ticks 767 128 := join (n := 64) (m := 64) block767_64 block831_64
private theorem block895_64 : Block ticks 895 64 := by unfold Block; decide
private theorem block959_64 : Block ticks 959 64 := by unfold Block; decide
private theorem block895_128 : Block ticks 895 128 := join (n := 64) (m := 64) block895_64 block959_64
private theorem block767_256 : Block ticks 767 256 := join (n := 128) (m := 128) block767_128 block895_128
private theorem block511_512 : Block ticks 511 512 := join (n := 256) (m := 256) block511_256 block767_256
private theorem block0_1023 : Block ticks 0 1023 := join (n := 511) (m := 512) block0_511 block511_512
private theorem block1023_64 : Block ticks 1023 64 := by unfold Block; decide
private theorem block1087_64 : Block ticks 1087 64 := by unfold Block; decide
private theorem block1023_128 : Block ticks 1023 128 := join (n := 64) (m := 64) block1023_64 block1087_64
private theorem block1151_64 : Block ticks 1151 64 := by unfold Block; decide
private theorem block1215_64 : Block ticks 1215 64 := by unfold Block; decide
private theorem block1151_128 : Block ticks 1151 128 := join (n := 64) (m := 64) block1151_64 block1215_64
private theorem block1023_256 : Block ticks 1023 256 := join (n := 128) (m := 128) block1023_128 block1151_128
private theorem block1279_64 : Block ticks 1279 64 := by unfold Block; decide
private theorem block1343_64 : Block ticks 1343 64 := by unfold Block; decide
private theorem block1279_128 : Block ticks 1279 128 := join (n := 64) (m := 64) block1279_64 block1343_64
private theorem block1407_64 : Block ticks 1407 64 := by unfold Block; decide
private theorem block1471_64 : Block ticks 1471 64 := by unfold Block; decide
private theorem block1407_128 : Block ticks 1407 128 := join (n := 64) (m := 64) block1407_64 block1471_64
private theorem block1279_256 : Block ticks 1279 256 := join (n := 128) (m := 128) block1279_128 block1407_128
private theorem block1023_512 : Block ticks 1023 512 := join (n := 256) (m := 256) block1023_256 block1279_256
private theorem block1535_64 : Block ticks 1535 64 := by unfold Block; decide
private theorem block1599_64 : Block ticks 1599 64 := by unfold Block; decide
private theorem block1535_128 : Block ticks 1535 128 := join (n := 64) (m := 64) block1535_64 block1599_64
private theorem block1663_64 : Block ticks 1663 64 := by unfold Block; decide
private theorem block1727_64 : Block ticks 1727 64 := by unfold Block; decide
private theorem block1663_128 : Block ticks 1663 128 := join (n := 64) (m := 64) block1663_64 block1727_64
private theorem block1535_256 : Block ticks 1535 256 := join (n := 128) (m := 128) block1535_128 block1663_128
private theorem block1791_64 : Block ticks 1791 64 := by unfold Block; decide
private theorem block1855_64 : Block ticks 1855 64 := by unfold Block; decide
private theorem block1791_128 : Block ticks 1791 128 := join (n := 64) (m := 64) block1791_64 block1855_64
private theorem block1919_64 : Block ticks 1919 64 := by unfold Block; decide
private theorem block1983_64 : Block ticks 1983 64 := by unfold Block; decide
private theorem block1919_128 : Block ticks 1919 128 := join (n := 64) (m := 64) block1919_64 block1983_64
private theorem block1791_256 : Block ticks 1791 256 := join (n := 128) (m := 128) block1791_128 block1919_128
private theorem block1535_512 : Block ticks 1535 512 := join (n := 256) (m := 256) block1535_256 block1791_256
private theorem block1023_1024 : Block ticks 1023 1024 := join (n := 512) (m := 512) block1023_512 block1535_512
private theorem block0_2047 : Block ticks 0 2047 := join (n := 1023) (m := 1024) block0_1023 block1023_1024
private theorem block2047_64 : Block ticks 2047 64 := by unfold Block; decide
private theorem block2111_64 : Block ticks 2111 64 := by unfold Block; decide
private theorem block2047_128 : Block ticks 2047 128 := join (n := 64) (m := 64) block2047_64 block2111_64
private theorem block2175_64 : Block ticks 2175 64 := by unfold Block; decide
private theorem block2239_64 : Block ticks 2239 64 := by unfold Block; decide
private theorem block2175_128 : Block ticks 2175 128 := join (n := 64) (m := 64) block2175_64 block2239_64
private theorem block2047_256 : Block ticks 2047 256 := join (n := 128) (m := 128) block2047_128 block2175_128
private theorem block2303_64 : Block ticks 2303 64 := by unfold Block; decide
private theorem block2367_64 : Block ticks 2367 64 := by unfold Block; decide
private theorem block2303_128 : Block ticks 2303 128 := join (n := 64) (m := 64) block2303_64 block2367_64
private theorem block2431_64 : Block ticks 2431 64 := by unfold Block; decide
private theorem block2495_64 : Block ticks 2495 64 := by unfold Block; decide
private theorem block2431_128 : Block ticks 2431 128 := join (n := 64) (m := 64) block2431_64 block2495_64
private theorem block2303_256 : Block ticks 2303 256 := join (n := 128) (m := 128) block2303_128 block2431_128
private theorem block2047_512 : Block ticks 2047 512 := join (n := 256) (m := 256) block2047_256 block2303_256
private theorem block2559_64 : Block ticks 2559 64 := by unfold Block; decide
private theorem block2623_64 : Block ticks 2623 64 := by unfold Block; decide
private theorem block2559_128 : Block ticks 2559 128 := join (n := 64) (m := 64) block2559_64 block2623_64
private theorem block2687_64 : Block ticks 2687 64 := by unfold Block; decide
private theorem block2751_64 : Block ticks 2751 64 := by unfold Block; decide
private theorem block2687_128 : Block ticks 2687 128 := join (n := 64) (m := 64) block2687_64 block2751_64
private theorem block2559_256 : Block ticks 2559 256 := join (n := 128) (m := 128) block2559_128 block2687_128
private theorem block2815_64 : Block ticks 2815 64 := by unfold Block; decide
private theorem block2879_64 : Block ticks 2879 64 := by unfold Block; decide
private theorem block2815_128 : Block ticks 2815 128 := join (n := 64) (m := 64) block2815_64 block2879_64
private theorem block2943_64 : Block ticks 2943 64 := by unfold Block; decide
private theorem block3007_64 : Block ticks 3007 64 := by unfold Block; decide
private theorem block2943_128 : Block ticks 2943 128 := join (n := 64) (m := 64) block2943_64 block3007_64
private theorem block2815_256 : Block ticks 2815 256 := join (n := 128) (m := 128) block2815_128 block2943_128
private theorem block2559_512 : Block ticks 2559 512 := join (n := 256) (m := 256) block2559_256 block2815_256
private theorem block2047_1024 : Block ticks 2047 1024 := join (n := 512) (m := 512) block2047_512 block2559_512
private theorem block3071_64 : Block ticks 3071 64 := by unfold Block; decide
private theorem block3135_64 : Block ticks 3135 64 := by unfold Block; decide
private theorem block3071_128 : Block ticks 3071 128 := join (n := 64) (m := 64) block3071_64 block3135_64
private theorem block3199_64 : Block ticks 3199 64 := by unfold Block; decide
private theorem block3263_64 : Block ticks 3263 64 := by unfold Block; decide
private theorem block3199_128 : Block ticks 3199 128 := join (n := 64) (m := 64) block3199_64 block3263_64
private theorem block3071_256 : Block ticks 3071 256 := join (n := 128) (m := 128) block3071_128 block3199_128
private theorem block3327_64 : Block ticks 3327 64 := by unfold Block; decide
private theorem block3391_64 : Block ticks 3391 64 := by unfold Block; decide
private theorem block3327_128 : Block ticks 3327 128 := join (n := 64) (m := 64) block3327_64 block3391_64
private theorem block3455_64 : Block ticks 3455 64 := by unfold Block; decide
private theorem block3519_64 : Block ticks 3519 64 := by unfold Block; decide
private theorem block3455_128 : Block ticks 3455 128 := join (n := 64) (m := 64) block3455_64 block3519_64
private theorem block3327_256 : Block ticks 3327 256 := join (n := 128) (m := 128) block3327_128 block3455_128
private theorem block3071_512 : Block ticks 3071 512 := join (n := 256) (m := 256) block3071_256 block3327_256
private theorem block3583_64 : Block ticks 3583 64 := by unfold Block; decide
private theorem block3647_64 : Block ticks 3647 64 := by unfold Block; decide
private theorem block3583_128 : Block ticks 3583 128 := join (n := 64) (m := 64) block3583_64 block3647_64
private theorem block3711_64 : Block ticks 3711 64 := by unfold Block; decide
private theorem block3775_64 : Block ticks 3775 64 := by unfold Block; decide
private theorem block3711_128 : Block ticks 3711 128 := join (n := 64) (m := 64) block3711_64 block3775_64
private theorem block3583_256 : Block ticks 3583 256 := join (n := 128) (m := 128) block3583_128 block3711_128
private theorem block3839_64 : Block ticks 3839 64 := by unfold Block; decide
private theorem block3903_64 : Block ticks 3903 64 := by unfold Block; decide
private theorem block3839_128 : Block ticks 3839 128 := join (n := 64) (m := 64) block3839_64 block3903_64
private theorem block3967_64 : Block ticks 3967 64 := by unfold Block; decide
private theorem block4031_64 : Block ticks 4031 64 := by unfold Block; decide
private theorem block3967_128 : Block ticks 3967 128 := join (n := 64) (m := 64) block3967_64 block4031_64
private theorem block3839_256 : Block ticks 3839 256 := join (n := 128) (m := 128) block3839_128 block3967_128
private theorem block3583_512 : Block ticks 3583 512 := join (n := 256) (m := 256) block3583_256 block3839_256
private theorem block3071_1024 : Block ticks 3071 1024 := join (n := 512) (m := 512) block3071_512 block3583_512
private theorem block2047_2048 : Block ticks 2047 2048 := join (n := 1024) (m := 1024) block2047_1024 block3071_1024
private theorem block0_4095 : Block ticks 0 4095 := join (n := 2047) (m := 2048) block0_2047 block2047_2048
private theorem block4095_64 : Block ticks 4095 64 := by unfold Block; decide
private theorem block4159_64 : Block ticks 4159 64 := by unfold Block; decide
private theorem block4095_128 : Block ticks 4095 128 := join (n := 64) (m := 64) block4095_64 block4159_64
private theorem block4223_64 : Block ticks 4223 64 := by unfold Block; decide
private theorem block4287_64 : Block ticks 4287 64 := by unfold Block; decide
private theorem block4223_128 : Block ticks 4223 128 := join (n := 64) (m := 64) block4223_64 block4287_64
private theorem block4095_256 : Block ticks 4095 256 := join (n := 128) (m := 128) block4095_128 block4223_128
private theorem block4351_64 : Block ticks 4351 64 := by unfold Block; decide
private theorem block4415_64 : Block ticks 4415 64 := by unfold Block; decide
private theorem block4351_128 : Block ticks 4351 128 := join (n := 64) (m := 64) block4351_64 block4415_64
private theorem block4479_64 : Block ticks 4479 64 := by unfold Block; decide
private theorem block4543_64 : Block ticks 4543 64 := by unfold Block; decide
private theorem block4479_128 : Block ticks 4479 128 := join (n := 64) (m := 64) block4479_64 block4543_64
private theorem block4351_256 : Block ticks 4351 256 := join (n := 128) (m := 128) block4351_128 block4479_128
private theorem block4095_512 : Block ticks 4095 512 := join (n := 256) (m := 256) block4095_256 block4351_256
private theorem block4607_64 : Block ticks 4607 64 := by unfold Block; decide
private theorem block4671_64 : Block ticks 4671 64 := by unfold Block; decide
private theorem block4607_128 : Block ticks 4607 128 := join (n := 64) (m := 64) block4607_64 block4671_64
private theorem block4735_64 : Block ticks 4735 64 := by unfold Block; decide
private theorem block4799_64 : Block ticks 4799 64 := by unfold Block; decide
private theorem block4735_128 : Block ticks 4735 128 := join (n := 64) (m := 64) block4735_64 block4799_64
private theorem block4607_256 : Block ticks 4607 256 := join (n := 128) (m := 128) block4607_128 block4735_128
private theorem block4863_64 : Block ticks 4863 64 := by unfold Block; decide
private theorem block4927_64 : Block ticks 4927 64 := by unfold Block; decide
private theorem block4863_128 : Block ticks 4863 128 := join (n := 64) (m := 64) block4863_64 block4927_64
private theorem block4991_64 : Block ticks 4991 64 := by unfold Block; decide
private theorem block5055_64 : Block ticks 5055 64 := by unfold Block; decide
private theorem block4991_128 : Block ticks 4991 128 := join (n := 64) (m := 64) block4991_64 block5055_64
private theorem block4863_256 : Block ticks 4863 256 := join (n := 128) (m := 128) block4863_128 block4991_128
private theorem block4607_512 : Block ticks 4607 512 := join (n := 256) (m := 256) block4607_256 block4863_256
private theorem block4095_1024 : Block ticks 4095 1024 := join (n := 512) (m := 512) block4095_512 block4607_512
private theorem block5119_64 : Block ticks 5119 64 := by unfold Block; decide
private theorem block5183_64 : Block ticks 5183 64 := by unfold Block; decide
private theorem block5119_128 : Block ticks 5119 128 := join (n := 64) (m := 64) block5119_64 block5183_64
private theorem block5247_64 : Block ticks 5247 64 := by unfold Block; decide
private theorem block5311_64 : Block ticks 5311 64 := by unfold Block; decide
private theorem block5247_128 : Block ticks 5247 128 := join (n := 64) (m := 64) block5247_64 block5311_64
private theorem block5119_256 : Block ticks 5119 256 := join (n := 128) (m := 128) block5119_128 block5247_128
private theorem block5375_64 : Block ticks 5375 64 := by unfold Block; decide
private theorem block5439_64 : Block ticks 5439 64 := by unfold Block; decide
private theorem block5375_128 : Block ticks 5375 128 := join (n := 64) (m := 64) block5375_64 block5439_64
private theorem block5503_64 : Block ticks 5503 64 := by unfold Block; decide
private theorem block5567_64 : Block ticks 5567 64 := by unfold Block; decide
private theorem block5503_128 : Block ticks 5503 128 := join (n := 64) (m := 64) block5503_64 block5567_64
private theorem block5375_256 : Block ticks 5375 256 := join (n := 128) (m := 128) block5375_128 block5503_128
private theorem block5119_512 : Block ticks 5119 512 := join (n := 256) (m := 256) block5119_256 block5375_256
private theorem block5631_64 : Block ticks 5631 64 := by unfold Block; decide
private theorem block5695_64 : Block ticks 5695 64 := by unfold Block; decide
private theorem block5631_128 : Block ticks 5631 128 := join (n := 64) (m := 64) block5631_64 block5695_64
private theorem block5759_64 : Block ticks 5759 64 := by unfold Block; decide
private theorem block5823_64 : Block ticks 5823 64 := by unfold Block; decide
private theorem block5759_128 : Block ticks 5759 128 := join (n := 64) (m := 64) block5759_64 block5823_64
private theorem block5631_256 : Block ticks 5631 256 := join (n := 128) (m := 128) block5631_128 block5759_128
private theorem block5887_64 : Block ticks 5887 64 := by unfold Block; decide
private theorem block5951_64 : Block ticks 5951 64 := by unfold Block; decide
private theorem block5887_128 : Block ticks 5887 128 := join (n := 64) (m := 64) block5887_64 block5951_64
private theorem block6015_64 : Block ticks 6015 64 := by unfold Block; decide
private theorem block6079_64 : Block ticks 6079 64 := by unfold Block; decide
private theorem block6015_128 : Block ticks 6015 128 := join (n := 64) (m := 64) block6015_64 block6079_64
private theorem block5887_256 : Block ticks 5887 256 := join (n := 128) (m := 128) block5887_128 block6015_128
private theorem block5631_512 : Block ticks 5631 512 := join (n := 256) (m := 256) block5631_256 block5887_256
private theorem block5119_1024 : Block ticks 5119 1024 := join (n := 512) (m := 512) block5119_512 block5631_512
private theorem block4095_2048 : Block ticks 4095 2048 := join (n := 1024) (m := 1024) block4095_1024 block5119_1024
private theorem block6143_64 : Block ticks 6143 64 := by unfold Block; decide
private theorem block6207_64 : Block ticks 6207 64 := by unfold Block; decide
private theorem block6143_128 : Block ticks 6143 128 := join (n := 64) (m := 64) block6143_64 block6207_64
private theorem block6271_64 : Block ticks 6271 64 := by unfold Block; decide
private theorem block6335_64 : Block ticks 6335 64 := by unfold Block; decide
private theorem block6271_128 : Block ticks 6271 128 := join (n := 64) (m := 64) block6271_64 block6335_64
private theorem block6143_256 : Block ticks 6143 256 := join (n := 128) (m := 128) block6143_128 block6271_128
private theorem block6399_64 : Block ticks 6399 64 := by unfold Block; decide
private theorem block6463_64 : Block ticks 6463 64 := by unfold Block; decide
private theorem block6399_128 : Block ticks 6399 128 := join (n := 64) (m := 64) block6399_64 block6463_64
private theorem block6527_64 : Block ticks 6527 64 := by unfold Block; decide
private theorem block6591_64 : Block ticks 6591 64 := by unfold Block; decide
private theorem block6527_128 : Block ticks 6527 128 := join (n := 64) (m := 64) block6527_64 block6591_64
private theorem block6399_256 : Block ticks 6399 256 := join (n := 128) (m := 128) block6399_128 block6527_128
private theorem block6143_512 : Block ticks 6143 512 := join (n := 256) (m := 256) block6143_256 block6399_256
private theorem block6655_64 : Block ticks 6655 64 := by unfold Block; decide
private theorem block6719_64 : Block ticks 6719 64 := by unfold Block; decide
private theorem block6655_128 : Block ticks 6655 128 := join (n := 64) (m := 64) block6655_64 block6719_64
private theorem block6783_64 : Block ticks 6783 64 := by unfold Block; decide
private theorem block6847_64 : Block ticks 6847 64 := by unfold Block; decide
private theorem block6783_128 : Block ticks 6783 128 := join (n := 64) (m := 64) block6783_64 block6847_64
private theorem block6655_256 : Block ticks 6655 256 := join (n := 128) (m := 128) block6655_128 block6783_128
private theorem block6911_64 : Block ticks 6911 64 := by unfold Block; decide
private theorem block6975_64 : Block ticks 6975 64 := by unfold Block; decide
private theorem block6911_128 : Block ticks 6911 128 := join (n := 64) (m := 64) block6911_64 block6975_64
private theorem block7039_64 : Block ticks 7039 64 := by unfold Block; decide
private theorem block7103_64 : Block ticks 7103 64 := by unfold Block; decide
private theorem block7039_128 : Block ticks 7039 128 := join (n := 64) (m := 64) block7039_64 block7103_64
private theorem block6911_256 : Block ticks 6911 256 := join (n := 128) (m := 128) block6911_128 block7039_128
private theorem block6655_512 : Block ticks 6655 512 := join (n := 256) (m := 256) block6655_256 block6911_256
private theorem block6143_1024 : Block ticks 6143 1024 := join (n := 512) (m := 512) block6143_512 block6655_512
private theorem block7167_64 : Block ticks 7167 64 := by unfold Block; decide
private theorem block7231_64 : Block ticks 7231 64 := by unfold Block; decide
private theorem block7167_128 : Block ticks 7167 128 := join (n := 64) (m := 64) block7167_64 block7231_64
private theorem block7295_64 : Block ticks 7295 64 := by unfold Block; decide
private theorem block7359_64 : Block ticks 7359 64 := by unfold Block; decide
private theorem block7295_128 : Block ticks 7295 128 := join (n := 64) (m := 64) block7295_64 block7359_64
private theorem block7167_256 : Block ticks 7167 256 := join (n := 128) (m := 128) block7167_128 block7295_128
private theorem block7423_64 : Block ticks 7423 64 := by unfold Block; decide
private theorem block7487_64 : Block ticks 7487 64 := by unfold Block; decide
private theorem block7423_128 : Block ticks 7423 128 := join (n := 64) (m := 64) block7423_64 block7487_64
private theorem block7551_64 : Block ticks 7551 64 := by unfold Block; decide
private theorem block7615_64 : Block ticks 7615 64 := by unfold Block; decide
private theorem block7551_128 : Block ticks 7551 128 := join (n := 64) (m := 64) block7551_64 block7615_64
private theorem block7423_256 : Block ticks 7423 256 := join (n := 128) (m := 128) block7423_128 block7551_128
private theorem block7167_512 : Block ticks 7167 512 := join (n := 256) (m := 256) block7167_256 block7423_256
private theorem block7679_64 : Block ticks 7679 64 := by unfold Block; decide
private theorem block7743_64 : Block ticks 7743 64 := by unfold Block; decide
private theorem block7679_128 : Block ticks 7679 128 := join (n := 64) (m := 64) block7679_64 block7743_64
private theorem block7807_64 : Block ticks 7807 64 := by unfold Block; decide
private theorem block7871_64 : Block ticks 7871 64 := by unfold Block; decide
private theorem block7807_128 : Block ticks 7807 128 := join (n := 64) (m := 64) block7807_64 block7871_64
private theorem block7679_256 : Block ticks 7679 256 := join (n := 128) (m := 128) block7679_128 block7807_128
private theorem block7935_64 : Block ticks 7935 64 := by unfold Block; decide
private theorem block7999_64 : Block ticks 7999 64 := by unfold Block; decide
private theorem block7935_128 : Block ticks 7935 128 := join (n := 64) (m := 64) block7935_64 block7999_64
private theorem block8063_64 : Block ticks 8063 64 := by unfold Block; decide
private theorem block8127_64 : Block ticks 8127 64 := by unfold Block; decide
private theorem block8063_128 : Block ticks 8063 128 := join (n := 64) (m := 64) block8063_64 block8127_64
private theorem block7935_256 : Block ticks 7935 256 := join (n := 128) (m := 128) block7935_128 block8063_128
private theorem block7679_512 : Block ticks 7679 512 := join (n := 256) (m := 256) block7679_256 block7935_256
private theorem block7167_1024 : Block ticks 7167 1024 := join (n := 512) (m := 512) block7167_512 block7679_512
private theorem block6143_2048 : Block ticks 6143 2048 := join (n := 1024) (m := 1024) block6143_1024 block7167_1024
private theorem block4095_4096 : Block ticks 4095 4096 := join (n := 2048) (m := 2048) block4095_2048 block6143_2048
private theorem block0_8191 : Block ticks 0 8191 := join (n := 4095) (m := 4096) block0_4095 block4095_4096
private theorem tick (u : Fin 8191) : ticks u.val := by simpa using block0_8191 u

def fine (v u : ℕ) := 24573*level v+clock v u
local notation "B" => (196584 : ℕ)

private theorem clockBound (v u : ℕ) : clock v u < 24573 := by
  have h₀ := Nat.mod_lt (3815*u) (show 0<8191 by decide)
  have h₁ := Nat.mod_lt (6621*u+6620) (show 0<8191 by decide)
  have h₂ := Nat.mod_lt (5947*u+4376) (show 0<8191 by decide)
  unfold clock
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

private theorem fineBound (v u : ℕ) : fine v u < B := by
  have l : level v < 8 := Nat.mod_lt _ (by decide)
  have c := clockBound v u
  unfold fine; omega

private theorem localStep (v : Fin 105) (u : Fin 8191) (h : ℕ)
    (pos : 2≤h) (cop : v.val.Coprime 105) (nextCop : (move 105 h v.val).Coprime 105)
    (nonzero : u.val≠0) :
    (13*B+1)+B*pen v.val+fine (move 105 h v.val) (move 8191 h u.val) ≤
      3*B*h+B*pen (move 105 h v.val)+fine v.val u.val := by
  let y := move 105 h v.val
  let z := move 8191 h u.val
  have big := fineBound y z
  have pv := penBound v
  change (13*B+1)+B*pen v.val+fine y z ≤ 3*B*h+B*pen y+fine v.val u.val
  by_cases sh : h<13
  · obtain ⟨weak,eqcase⟩ := small v ⟨h,sh⟩ cop nextCop pos
    change 13+pen v.val ≤ 3*h+pen y at weak
    by_cases eq : 13+pen v.val=3*h+pen y
    · have decrease : fine y z<fine v.val u.val := by
        rcases eqcase eq with drop|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
        · change level y<level v.val at drop
          have bound := clockBound y z
          unfold fine; omega
        · change y=103 at c
          change h=7 at b
          have dl : level 103=level 73 := by decide
          have dt := (tick u).1 nonzero
          simp only [fine,c,a,z,b,dl]
          omega
        · change y=88 at c
          change h=3 at b
          have dl : level 88=level 103 := by decide
          have dt := (tick u).2.1
          simp only [fine,c,a,z,b,dl]
          omega
        · change y=73 at c
          change h=3 at b
          have dl : level 73=level 88 := by decide
          have dt := (tick u).2.2
          simp only [fine,c,a,z,b,dl]
          omega
      omega
    · omega
  · omega

private theorem project {p a b h : ℕ} (hp : 0<p) (eq : b+1=2^h*a) :
    b%p=move p h (a%p) := by
  have left : (b+1+(p-1))%p=b%p := by
    rw [show b+1+(p-1)=b+p by omega]; exact Nat.add_mod_right _ _
  rw [←left,eq]
  exact (((Nat.mod_modEq a p).symm.mul_left (2^h)).add_right (p-1))

/-- A finite segment avoiding the four sieve primes. The jump sizes
are arbitrary integers at least two. -/
theorem finite_growth (L : ℕ) (x h : ℕ → ℕ)
    (edges : ∀ i<L, x (i+1)+1=2^(h i)*x i)
    (large : ∀ i<L, 2≤h i)
    (units : ∀ i≤L, (x i%105).Coprime 105 ∧ x i%8191≠0) :
    (13*B+1)*L ≤ 3*B*(∑ i ∈ Finset.range L, h i)+24*B-1 := by
  let v (i : ℕ) : Fin 105 := ⟨x i%105,Nat.mod_lt _ (by decide)⟩
  let u (i : ℕ) : Fin 8191 := ⟨x i%8191,Nat.mod_lt _ (by decide)⟩
  have go (i : ℕ) (hi : i<L) :
      (13*B+1)+B*pen (v i).val+fine (v (i+1)).val (u (i+1)).val ≤
        3*B*h i+B*pen (v (i+1)).val+fine (v i).val (u i).val := by
    have ev : (v (i+1)).val=move 105 (h i) (v i).val := project (by decide) (edges i hi)
    have eu : (u (i+1)).val=move 8191 (h i) (u i).val := project (by decide) (edges i hi)
    rw [ev,eu]
    exact localStep _ _ _ (large i hi) (units i hi.le).1 (ev ▸ (units (i+1) hi).1) (units i hi.le).2
  have total (k : ℕ) (hk : k≤L) :
      (13*B+1)*k+B*pen (v 0).val+fine (v k).val (u k).val ≤
        3*B*(∑ i ∈ Finset.range k, h i)+B*pen (v k).val+fine (v 0).val (u 0).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have step := go k (by omega)
      rw [Finset.sum_range_succ,
        show (13*B+1)*(k+1)=(13*B+1)*k+(13*B+1) from Nat.mul_succ _ _,
        show 3*B*((∑ i ∈ Finset.range k, h i)+h k)=
          3*B*(∑ i ∈ Finset.range k, h i)+3*B*h k from Nat.mul_add _ _ _]
      omega
  have t := total L le_rfl
  have vBound := penBound (v L)
  have fBound := fineBound (v 0).val (u 0).val
  omega

/-- The ordinary prime-chain formulation on a segment above the sieve primes. -/
theorem large_prime_growth (L : ℕ) (q h : ℕ → ℕ)
    (prime : ∀ i≤L, (q i).Prime) (above : ∀ i≤L, 8191<q i)
    (edges : ∀ i<L, q (i+1)+1=2^(h i)*q i) (jumps : ∀ i<L, 2≤h i) :
    (13*B+1)*L ≤ 3*B*(∑ i ∈ Finset.range L, h i)+24*B-1 := by
  apply finite_growth L q h edges jumps
  intro i hi
  have pr := prime i hi
  have gt := above i hi
  have unit (t : ℕ) (ht : 0<t) (lt : t<q i) : (q i).Coprime t :=
    pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht lt)
  constructor
  · change (q i%105).gcd 105=1
    rw [←Nat.gcd_rec]
    exact (unit 105 (by decide) (by omega)).symm
  · intro zero
    have cp := unit 8191 (by decide) gt
    change (q i).gcd 8191=1 at cp
    have eq := Nat.gcd_rec 8191 (q i)
    rw [zero] at eq
    simp [Nat.gcd_comm,cp] at eq

#print axioms large_prime_growth
#print axioms finite_growth
end Erdos1052.PrimeChainGrowth
