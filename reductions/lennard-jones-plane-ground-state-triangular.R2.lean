import OMAStatements.S_lennard_jones_plane_ground_state_triangular
import Mathlib
/- 根据 Keqin Hu 等，FormalChem/FormalChem-Research (Apache-2.0)
LJ2DCrystallization/Crystallization 下的证明裁剪和移植到 Lean 4.33.1。
原作的若干解析估计和区间算法改编自 OpenAI, openai/math 090 (Apache-2.0)。
本移植只证明二维有限粒子的能量下界。区间运算、覆盖证明、与题设的衔接和归约均有修改。
来源 https://github.com/FormalChem/FormalChem-Research/tree/a68103d12023fe99f370aa08329108d8eef9e976/lean/FormalChemResearch/LJ2DCrystallization/Crystallization -/

open OMA.S_lennard_jones_plane_ground_state_triangular MeasureTheory Filter
namespace PlaneFourier
theorem cos_double_sum_eq_squares {N : ℕ} (X : Fin N → E2) (ξ : E2) :
    (∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ)) =
      (∑ i, Real.cos (2 * Real.pi * inner ℝ (X i) ξ)) ^ 2 +
      (∑ i, Real.sin (2 * Real.pi * inner ℝ (X i) ξ)) ^ 2 := by
  simp only [inner_sub_left, mul_sub, Real.cos_sub, Finset.sum_add_distrib, sq,
    ← Finset.mul_sum, ← Finset.sum_mul]
theorem cos_double_sum_nonneg {N : ℕ} (X : Fin N → E2) (ξ : E2) :
    0 ≤ ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  rw [cos_double_sum_eq_squares]
  positivity
theorem bochner_double_sum_eq_integral {N : ℕ} (X : Fin N → E2)
    (f fhat : E2 → ℝ) (hint : Integrable fhat)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    (∑ i, ∑ j, f (X i - X j)) =
      ∫ ξ, fhat ξ * ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ) := by
  let K (i j : Fin N) (ξ : E2) := fhat ξ * Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ)
  have hK (i j : Fin N) : Integrable (K i j) := by
    apply hint.mul_bdd (c := 1)
    · exact (show Continuous (fun ξ : E2 => Real.cos (2 * Real.pi * inner ℝ (X i - X j) ξ))
        by fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => Real.abs_cos_le_one _
  simp only [Finset.mul_sum]
  change _ = ∫ ξ, ∑ i, ∑ j, K i j ξ
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hK i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hK _ j)]
  simp only [hinv, K]
theorem bochner_double_sum_nonneg {N : ℕ} (X : Fin N → E2)
    (f fhat : E2 → ℝ) (hint : Integrable fhat) (hpos : ∀ ξ, 0 ≤ fhat ξ)
    (hinv : ∀ x, f x = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    0 ≤ ∑ i, ∑ j, f (X i - X j) := by
  rw [bochner_double_sum_eq_integral X f fhat hint hinv]
  exact integral_nonneg fun ξ => mul_nonneg (hpos ξ) (cos_double_sum_nonneg X ξ)
end PlaneFourier
namespace OMA.R_lennard_jones_plane_ground_state_triangular_R2
open OMA.S_lennard_jones_plane_ground_state_triangular MeasureTheory

open Complex (I)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem profile_family :
  let scale : ℤ := 2^160
  let inside (w : ℤ × ℤ) (x : ℝ) := (w.1:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ w.2
  let contains (w : (ℤ × ℤ) × ℤ × ℤ) (z : ℂ) := inside w.1 z.re ∧ inside w.2 z.im
  let CposBox : ℤ × ℤ :=
    ⟨31238626838861523805555102801251049438172526866967, 31238626838861523805555102801251049438174368144987⟩
  let CnegBox : ℤ × ℤ :=
    ⟨74017812131647235042854436300796001844688047934309, 74017812131647235042854436300796001844690229325543⟩
  let c1Box : Fin 16 → (ℤ × ℤ) × ℤ × ℤ := ![
   ⟨⟨10649354550844968430033760220321558710652017731975, 10649354550844968430033760220321558838626362415977⟩,
    ⟨-46279801389636, 46279801390466⟩⟩,
   ⟨⟨19923033678512832068299640597158856376546801273333, 19923033678512832068299640597158856605876080986936⟩,
    ⟨8355761499683753100230275974704615348535185021032, 8355761499683753100230275974704615562283211490883⟩⟩,
   ⟨⟨15690030729067144209495227381119434431645626458744, 15690030729067144209495227381119434613893392501494⟩,
    ⟨14101828174264529641866688747558242045236642432019, 14101828174264529641866688747558242244669175611484⟩⟩,
   ⟨⟨9525618383793751308317138149548180315261285292551, 9525618383793751308317138149548180461355165733147⟩,
    ⟨16719159910028720143986825279550105809665233701423, 16719159910028720143986825279550105975824047296878⟩⟩,
   ⟨⟨2673460459245614180357430351605423487012445344667, 2673460459245614180357430351605423607589092240864⟩,
    ⟨16920776645391649552300723204029792369152720819217, 16920776645391649552300723204029792481160946600882⟩⟩,
   ⟨⟨-2585967145273780138550481194880122710596490277605, -2585967145273780138550481194880122625488644115452⟩,
    ⟨14559425256280610853487948535939695383782046977009, 14559425256280610853487948535939695464687071880867⟩⟩,
   ⟨⟨-6645460473630221381367661924251337131893135918513, -6645460473630221381367661924251337076838599851219⟩,
    ⟨10852994687925931888625547930230060396525473259872, 10852994687925931888625547930230060453723462733979⟩⟩,
   ⟨⟨-8323993224027136418467530837448660290440803776109, -8323993224027136418467530837448660247945773141622⟩,
    ⟨7303002621182162484921240381186734055432834048113, 7303002621182162484921240381186734089382652765353⟩⟩,
   ⟨⟨-7716020564393665333070644902929295092520413195364, -7716020564393665333070644902929295058929282185722⟩,
    ⟨3280902826398705820142924352800927508687023817592, 3280902826398705820142924352800927535040379318100⟩⟩,
   ⟨⟨-5784079908996429949194233289767391141152838740934, -5784079908996429949194233289767391120240797946492⟩,
    ⟨203895750043588026717490336946601219471595292812, 203895750043588026717490336946601244360893325925⟩⟩,
   ⟨⟨-3871375806158513700805746197638118465624067593463, -3871375806158513700805746197638118454367593121867⟩,
    ⟨-1503302252043492961737940838112765044296704423512, -1503302252043492961737940838112765021823334232144⟩⟩,
   ⟨⟨-1844625569584492831886008331355589131602085806964, -1844625569584492831886008331355589114654301950727⟩,
    ⟨-1875288563211709894386004658159416015335369778423, -1875288563211709894386004658159416000847557366801⟩⟩,
   ⟨⟨-784392534313975325346008877033227655174569320588, -784392534313975325346008877033227641810799957751⟩,
    ⟨-1228582599006581196669192581740397324557495385641, -1228582599006581196669192581740397314305281121032⟩⟩,
   ⟨⟨-473541017241542170519566207917092412214050002789, -473541017241542170519566207917092402281245749150⟩,
    ⟨-575618209230886598821810447479595512141996155499, -575618209230886598821810447479595504708056593046⟩⟩,
   ⟨⟨-444268805293190086826317672498922007299601451261, -444268805293190086826317672498922002986255909498⟩,
    ⟨152593701410958117221182327995395909244272070447, 152593701410958117221182327995395916178808302222⟩⟩,
   ⟨⟨-24045028476, 24045029413⟩,
    ⟨490066596175615558570878602767295288644163934210, 490066596175615558570878602767295292419034591882⟩⟩]
  let c2Box : Fin 16 → (ℤ × ℤ) × ℤ × ℤ := ![
   ⟨⟨-46628633285769963751409908167874686753183036920267, -46628633285769963751409908167874686629669216352849⟩,
    ⟨-44049531027316, 44049531026583⟩⟩,
   ⟨⟨-67394169628757598907957283441639569718966479980731, -67394169628757598907957283441639569498095434501874⟩,
    ⟨-51929532975557555493616384357305199779671221476383, -51929532975557555493616384357305199574381460099460⟩⟩,
   ⟨⟨-38013899492267420521558212786486975783048433509217, -38013899492267420521558212786486975608005052895771⟩,
    ⟨-61896364963213558829232008354663668677162571128628, -61896364963213558829232008354663668484934436171867⟩⟩,
   ⟨⟨-8114205943906686234140546770006493900928971799986, -8114205943906686234140546770006493760337234254435⟩,
    ⟨-79385251124500130730630216885438490670747591387641, -79385251124500130730630216885438490510090914726140⟩⟩,
   ⟨⟨38663895885272448213451441784564938719764410711630, 38663895885272448213451441784564938836585680268944⟩,
    ⟨-63820651322199163863854320753043927834176736234202, -63820651322199163863854320753043927725923887424082⟩⟩,
   ⟨⟨48204614560451737033582523665125698198355576560784, 48204614560451737033582523665125698281183694351964⟩,
    ⟨-31091318588508899430439647766188820749668092971698, -31091318588508899430439647766188820671042792954347⟩⟩,
   ⟨⟨53484809484489787766824215260282690554230502931243, 53484809484489787766824215260282690608062052191023⟩,
    ⟨-16272032096555798402386348880699049380824281303372, -16272032096555798402386348880699049324849281038798⟩⟩,
   ⟨⟨58420294395207545352091391989589816436970732336790, 58420294395207545352091391989589816478890673112894⟩,
    ⟨13521625127089469788522759174043758867308606403307, 13521625127089469788522759174043758900683326260685⟩⟩,
   ⟨⟨33073326003012835830468817503620821650946201847627, 33073326003012835830468817503620821684302472949911⟩,
    ⟨34949383309724721078567104997380781479284018264146, 34949383309724721078567104997380781505402512858266⟩⟩,
   ⟨⟨14604784347689337406212020166691355021586398484142, 14604784347689337406212020166691355042415699617916⟩,
    ⟨36247165193740550102636672453243507913683460143902, 36247165193740550102636672453243507938490019760899⟩⟩,
   ⟨⟨-1755929298438337210149113498834515218703864914616, -1755929298438337210149113498834515207472897352337⟩,
    ⟨40158024741866712387890182048474406323040936376512, 40158024741866712387890182048474406345488805251052⟩⟩,
   ⟨⟨-23164414299574313566343075416541179187914227067250, -23164414299574313566343075416541179170974152953727⟩,
    ⟨24346366732119090488284303475044761212973119198795, 24346366732119090488284303475044761227453223472562⟩⟩,
   ⟨⟨-19737229647978454227245689954318966812527828113003, -19737229647978454227245689954318966799167317983745⟩,
    ⟨5374277975139518113486816198706905590544612515213, 5374277975139518113486816198706905600793566172051⟩⟩,
   ⟨⟨-13409075210927926690350943774475511023283129064625, -13409075210927926690350943774475511013352724696909⟩,
    ⟨-584472104033925815412867241743671677899142473231, -584472104033925815412867241743671670467605391030⟩⟩,
   ⟨⟨-8246395115951627633006639295663724883789119164629, -8246395115951627633006639295663724879478053663213⟩,
    ⟨-6593901924532617977143952315767302360424781815639, -6593901924532617977143952315767302353492526336585⟩⟩,
   ⟨⟨-22909711296, 22909699401⟩,
    ⟨-5938125832363796519854661188949581493526486042869, -5938125832363796519854661188949581489753885661545⟩⟩]
  let d1Box : Fin 16 → (ℤ × ℤ) × ℤ × ℤ := ![
   ⟨⟨-2045003243031991246490669594808593583746043200271, -2045003243031991246490669594808593581629005389995⟩,
    ⟨-1058520437780, 1058520438380⟩⟩,
   ⟨⟨-511250810757997811622667398702148397677843391940, -511250810757997811622667398702148393665918755922⟩,
    ⟨-2066195552501811194013660810738945408590493249705, -2066195552501811194013660810738945404578564044330⟩⟩,
   ⟨⟨-1022501621515995623245334797404296793049223953117, -1022501621515995623245334797404296789638300340278⟩,
    ⟨-590341586429088912575331660211127260729614615639, -590341586429088912575331660211127257318687464770⟩⟩,
   ⟨⟨-681667747677330415496889864936197862194477099225, -681667747677330415496889864936197859597205768915⟩,
    ⟨-2361366345716355650301326640844509037395241144076, -2361366345716355650301326640844509034797967188624⟩⟩,
   ⟨⟨1704169369193326038742224662340494651356735317816, 1704169369193326038742224662340494653122471838985⟩,
    ⟨-1771024759287266737725994980633381777955321517377, -1771024759287266737725994980633381776189584736025⟩⟩,
   ⟨⟨852084684596663019371112331170247325586346900508, 852084684596663019371112331170247326653256678841⟩,
    ⟨295170793214544456287665830105563628978620875097, 295170793214544456287665830105563630045530164535⟩⟩,
   ⟨⟨681667747677330415496889864936197860611087573277, 681667747677330415496889864936197861180595290111⟩,
    ⟨-1180683172858177825150663320422254518333055785805, -1180683172858177825150663320422254517763548386327⟩⟩,
   ⟨⟨2045003243031991246490669594808593582554253594870, 2045003243031991246490669594808593582820795003553⟩,
    ⟨590341586429088912575331660211127258890880464413, 590341586429088912575331660211127259157421618356⟩⟩,
   ⟨⟨-54230231034, 54230230127⟩,
    ⟨1180683172858177825150663320422254517994071922281, 1180683172858177825150663320422254518102532248624⟩⟩,
   ⟨⟨511250810757997811622667398702148395652799249919, 511250810757997811622667398702148395690962900059⟩,
    ⟨295170793214544456287665830105563629492993726276, 295170793214544456287665830105563629531157314002⟩⟩,
   ⟨⟨-5900935658, 5900937950⟩,
    ⟨1180683172858177825150663320422254518042401165308, 1180683172858177825150663320422254518054203005599⟩⟩,
   ⟨⟨-1022501621515995623245334797404296791345563646545, -1022501621515995623245334797404296791341960651061⟩,
    ⟨590341586429088912575331660211127259022349552355, 590341586429088912575331660211127259025952534872⟩⟩,
   ⟨⟨-340833873838665207748444932468098930448690824087, -340833873838665207748444932468098930447150609822⟩,
    ⟨-590341586429088912575331660211127259024921147746, -590341586429088912575331660211127259023380937481⟩⟩,
   ⟨⟨-170416936919332603874222466234049465224528331390, -170416936919332603874222466234049465223392384398⟩,
    ⟨295170793214544456287665830105563629511507548779, 295170793214544456287665830105563629512643494865⟩⟩,
   ⟨⟨-340833873838665207748444932468098930448459658631, -340833873838665207748444932468098930447381775944⟩,
    ⟨-590341586429088912575331660211127259024689983972, -590341586429088912575331660211127259023612101367⟩⟩,
   ⟨⟨340833873838665207748444932468098930447384507479, 340833873838665207748444932468098930448456925788⟩,
    ⟨-536209515, 536208838⟩⟩]
  let d2Box : Fin 16 → (ℤ × ℤ) × ℤ × ℤ := ![
   ⟨⟨2045003243031991246490669594808593581629005389994, 2045003243031991246490669594808593583746043200270⟩,
    ⟨-1058520438379, 1058520437781⟩⟩,
   ⟨⟨511250810757997811622667398702148393665918755921, 511250810757997811622667398702148397677843391939⟩,
    ⟨2066195552501811194013660810738945404578564044331, 2066195552501811194013660810738945408590493249706⟩⟩,
   ⟨⟨1022501621515995623245334797404296789638300340277, 1022501621515995623245334797404296793049223953116⟩,
    ⟨590341586429088912575331660211127257318687464771, 590341586429088912575331660211127260729614615640⟩⟩,
   ⟨⟨681667747677330415496889864936197859597205768914, 681667747677330415496889864936197862194477099224⟩,
    ⟨2361366345716355650301326640844509034797967188625, 2361366345716355650301326640844509037395241144077⟩⟩,
   ⟨⟨-1704169369193326038742224662340494653122471838986, -1704169369193326038742224662340494651356735317817⟩,
    ⟨1771024759287266737725994980633381776189584736026, 1771024759287266737725994980633381777955321517378⟩⟩,
   ⟨⟨-852084684596663019371112331170247326653256678842, -852084684596663019371112331170247325586346900509⟩,
    ⟨-295170793214544456287665830105563630045530164534, -295170793214544456287665830105563628978620875096⟩⟩,
   ⟨⟨-681667747677330415496889864936197861180595290112, -681667747677330415496889864936197860611087573278⟩,
    ⟨1180683172858177825150663320422254517763548386328, 1180683172858177825150663320422254518333055785806⟩⟩,
   ⟨⟨-2045003243031991246490669594808593582820795003554, -2045003243031991246490669594808593582554253594871⟩,
    ⟨-590341586429088912575331660211127259157421618355, -590341586429088912575331660211127258890880464412⟩⟩,
   ⟨⟨-54230230128, 54230231033⟩,
    ⟨-1180683172858177825150663320422254518102532248623, -1180683172858177825150663320422254517994071922280⟩⟩,
   ⟨⟨-511250810757997811622667398702148395690962900060, -511250810757997811622667398702148395652799249920⟩,
    ⟨-295170793214544456287665830105563629531157314001, -295170793214544456287665830105563629492993726275⟩⟩,
   ⟨⟨-5900937951, 5900935657⟩,
    ⟨-1180683172858177825150663320422254518054203005598, -1180683172858177825150663320422254518042401165307⟩⟩,
   ⟨⟨1022501621515995623245334797404296791341960651060, 1022501621515995623245334797404296791345563646544⟩,
    ⟨-590341586429088912575331660211127259025952534871, -590341586429088912575331660211127259022349552354⟩⟩,
   ⟨⟨340833873838665207748444932468098930447150609821, 340833873838665207748444932468098930448690824086⟩,
    ⟨590341586429088912575331660211127259023380937482, 590341586429088912575331660211127259024921147747⟩⟩,
   ⟨⟨170416936919332603874222466234049465223392384397, 170416936919332603874222466234049465224528331389⟩,
    ⟨-295170793214544456287665830105563629512643494864, -295170793214544456287665830105563629511507548778⟩⟩,
   ⟨⟨340833873838665207748444932468098930447381775943, 340833873838665207748444932468098930448459658630⟩,
    ⟨590341586429088912575331660211127259023612101368, 590341586429088912575331660211127259024689983973⟩⟩,
   ⟨⟨-340833873838665207748444932468098930448456925789, -340833873838665207748444932468098930447384507480⟩,
    ⟨-536208837, 536209516⟩⟩]
  let bGeom := Real.sqrt 3 / 2
  let hDamp : ℝ := 17 / 50
  let HDamp : ℝ := 27 / 50
  let tFreq (j : Fin 16) : ℝ := j.val / 18
  let waveDen (k t : ℝ) : ℝ := k^2+t^2
  let Xwave (k t : ℝ) : ℝ := (4/3)/waveDen k t
  let lambda (k t : ℝ) : ℂ := ((k:ℂ)+I*t)/(bGeom*waveDen k t : ℝ)
  let zeta (k v t : ℝ) : ℂ := -(t:ℂ)*(Xwave k t:ℂ)+I*(k*Xwave k t-v:ℝ)
  let rate (k : ℝ) (out : Bool) (t : ℝ) : ℂ :=
    if out then Complex.I * Real.pi * zeta k hDamp t
    else ((Real.pi * (hDamp - k) : ℝ) : ℂ) + Complex.I * Real.pi * t
  let factor (k : ℝ) (out : Bool) (t : ℝ) : ℂ := if out then lambda k t else 1
  let carrier (k : ℝ) (out : Bool) (s t : ℝ) : ℂ :=
    factor k out t * Complex.exp (rate k out t * s)
  let mode (v : Fin 16 → ℂ) (k : ℝ) (out : Bool) (s : ℝ) : ℝ :=
    ∑ j, (v j * rate k out (tFreq j) ^ (0:ℕ) * carrier k out s (tFreq j)).re
  let jet (a b c d : Fin 16 → ℂ) (s : ℝ) :=
    mode a HDamp false s + mode b HDamp true s + (mode c hDamp false s + mode d hDamp true s)
  let cScale := Real.pi * (2 / Real.sqrt 3)
  let vs (n : ℕ) (x : ℝ) := Nat.rec (motive := fun _ => ℝ) x⁻¹ (fun k r => (1 + ((k+1:ℕ):ℝ)*r)/x) n
  let ei (n : ℕ) (x : ℝ) := ∫ u in Set.Ioi (0:ℝ), Real.exp (-x*u) / (1+u)^n
  let wt (s : ℝ) := Real.exp ((Real.pi*hDamp-cScale)*s)
  ∃ S : Set ((ℝ → ℝ) × (ℝ → ℝ)), ∀ J, J ∈ S ↔
    ∃ (P Q : ℝ) (a b c d : Fin 16 → ℂ),
      inside CposBox P ∧ inside CnegBox Q ∧
      (∀ j, contains (c1Box j) (a j)) ∧ (∀ j, contains (c2Box j) (b j)) ∧
      (∀ j, contains (d1Box j) (c j)) ∧ (∀ j, contains (d2Box j) (d j)) ∧
      J = ((fun s => wt s * (P*vs 5 (cScale*s) - Q*vs 2 (cScale*s)) - jet a b c d s),
           (fun s => wt s * (P*ei 6 (cScale*s) - Q*ei 3 (cScale*s)) + jet b a d c s)) := by
  have build (p : ((ℝ → ℝ) × (ℝ → ℝ)) → Prop) :
      ∃ S : Set ((ℝ → ℝ) × (ℝ → ℝ)), ∀ J, J ∈ S ↔ p J := ⟨{J | p J}, fun _ => Iff.rfl⟩
  exact build _
def H1 : Prop :=
  (∀ s ∈ Set.Icc ((1/25) : ℝ) (29/2), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min m s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s) →
  let Z := fun k : ℕ => ∑' p : {v : ℤ × ℤ // v ≠ (0,0)},
    (((p.val.1 ^ 2 + p.val.1 * p.val.2 + p.val.2 ^ 2 : ℤ) : ℝ)⁻¹) ^ k
  ∃ (c : ℝ) (f g : E2 → ℝ), Integrable g ∧ (∀ ξ, 0 ≤ g ξ) ∧
    (∀ u, f u = ∫ ξ, g ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)) ∧
    (∀ x : E2, x ≠ 0 → f (c • x) ≤ ‖x‖⁻¹ ^ 12 - 2 * ‖x‖⁻¹ ^ 6) ∧
    -(1 / 2 : ℝ) * f 0 = -(Z 3 ^ 2) / (2 * Z 6)
def H2 : Prop :=
  ∀ s ∈ Set.Icc ((1/25) : ℝ) (139/50), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min m s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s
def H3 : Prop :=
  ∀ s ∈ Set.Icc ((139/50) : ℝ) (1173/200), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min m s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s
def H4 : Prop :=
  ∀ s ∈ Set.Icc ((1173/200) : ℝ) (29/2), ∃ i : Fin 10,
    let m : ℝ := ((![1,3,4,7,9,12,13,16,19,21] : Fin 10 → ℕ) i : ℕ)
    let t := min m s
    let e : ℝ := if 29/2 ≤ t then 16/10^6 else if 12 ≤ t then 18/10^6 else if 2 ≤ t then 14/10000 else if 1 ≤ t then 44/10000 else 145/1000
    ∀ J ∈ Classical.choose OMA.R_lennard_jones_plane_ground_state_triangular_R2.profile_family,
      ((J.1 m = 0 ∧ deriv J.1 m = 0) ∧ (J.2 m = 0 ∧ deriv J.2 m = 0)) →
      s ≠ m → e * (s-m)^2 < J.1 s ∧ e * (s-m)^2 < J.2 s
lemma zeta_eq (k : ℕ) :
    zeta ((2*k : ℕ) : ℝ) =
      ∑' p : {v : ℤ × ℤ // v ≠ (0,0)},
        (((p.val.1 ^ 2 + p.val.1 * p.val.2 + p.val.2 ^ 2 : ℤ) : ℝ)⁻¹) ^ k := by
  let F (v : ℤ × ℤ) := (((v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 : ℤ) : ℝ)⁻¹) ^ k
  change _ = ∑' p : {v : ℤ × ℤ | v ≠ (0,0)}, F p.val
  rw [tsum_subtype {v : ℤ × ℤ | v ≠ (0,0)} F]
  unfold zeta
  refine tsum_congr fun ⟨a,b⟩ => ?_
  by_cases h : (a,b) = (0,0)
  · simp [h, Set.indicator, show (0 : ℤ × ℤ) = (0,0) from rfl]
  have hn : ‖triangular a b‖ ^ 2 = ((a ^ 2 + a*b + b ^ 2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [triangular, div_pow, mul_pow, Real.sq_sqrt]
    ring
  rw [if_neg (show (a,b) ≠ (0 : ℤ × ℤ) from h), Set.indicator_of_mem (by exact h)]
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, pow_mul, hn]
  simp only [F, inv_pow]
lemma double_energy {N : ℕ} (X : Fin N → E2) :
    (∑ i, ∑ j with j ≠ i, (‖X i - X j‖⁻¹ ^ 12 - 2 * ‖X i - X j‖⁻¹ ^ 6)) =
      2 * energy X := by
  let V (i j : Fin N) := ‖X i - X j‖⁻¹ ^ 12 - 2 * ‖X i - X j‖⁻¹ ^ 6
  have hs (i j : Fin N) : V i j = V j i := by simp only [V, norm_sub_rev (X i)]
  have h (i j : Fin N) :
      (if j ≠ i then V i j else 0) =
      (if i < j then V i j else 0) + (if j < i then V j i else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt, hij.ne']
    · simp
    · simp [hij, hij.not_gt, hij.ne, hs j i]
  have swap : (∑ i, ∑ j, if j < i then V j i else 0) =
      (∑ i, ∑ j, if i < j then V i j else 0) := Finset.sum_comm
  have hi (i : Fin N) : Finset.Ioi i = Finset.univ.filter (i < ·) := by
    ext j
    simp
  change (∑ i, ∑ j with j ≠ i, V i j) = _
  simp only [Finset.sum_filter, h, Finset.sum_add_distrib, swap, ← two_mul]
  simp only [energy, hi, Finset.sum_filter, dist_eq_norm, V, inv_pow]
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_lennard_jones_plane_ground_state_triangular.main := by
  intro hc ha hb hd N _ X hX
  obtain ⟨c, f, g, hg, hp, hi, hm, hz⟩ := hc (by
    intro s hs
    rcases le_total s (139/50) with h0 | h0
    · exact ha s ⟨hs.1,h0⟩
    rcases le_total s (1173/200) with h1 | h1
    · exact hb s ⟨h0,h1⟩
    exact hd s ⟨h1,hs.2⟩)
  have hsum := PlaneFourier.bochner_double_sum_nonneg (fun i => c • X i) f g hg hp hi
  have hrow (i : Fin N) : (∑ j, f (c • X i - c • X j)) =
      (∑ j with j ≠ i, f (c • X i - c • X j)) + f 0 := by
    simp [Finset.filter_ne']
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcmp : (∑ i, ∑ j with j ≠ i, f (c • X i - c • X j)) ≤ 2 * energy X := by
    rw [← double_energy]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    rw [← smul_sub]
    exact hm _ (sub_ne_zero.mpr (hX.ne (Finset.mem_filter.mp hj).2.symm))
  have h3 := zeta_eq 3
  have h6 := zeta_eq 6
  rw [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num] at h3
  rw [show ((2 * 6 : ℕ) : ℝ) = 12 by norm_num] at h6
  have he : -(zeta 6 ^ 2 / (2 * zeta 12)) = -(1 / 2 : ℝ) * f 0 := by
    rw [hz, h3, h6, neg_div]
  rw [he]
  linarith
end OMA.R_lennard_jones_plane_ground_state_triangular_R2

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
