import FiniteLocalNumbers
import FiniteLocalAnalysis
import PhysicalPotential

noncomputable section
open Set FiveRiesz
namespace FiveFiniteLocal

private theorem inputs {x y : ℝ} (hx : x∈XBox) (hy : y∈YBox) :
    0≤x ∧ 0≤y ∧ 0≤x*y ∧ x*y≤0.00358 ∧ 2*x^2-1<1 ∧ 2*y^2-1<1 := by
  obtain ⟨h1,h2⟩ := x_coarse hx
  obtain ⟨h3,h4⟩ := y_coarse hy
  have h0x : 0≤x := by linarith
  have h0y : 0≤y := by linarith
  have hm := mul_le_mul h2 h4 h0y (by norm_num)
  have ha := pow_le_pow_left₀ h0x h2 2
  have hb := pow_le_pow_left₀ h0y h4 2
  exact ⟨h0x,h0y,mul_nonneg h0x h0y,by linarith only [hm],by linarith only [ha],
    by linarith only [hb]⟩

private theorem derivatives {x y : ℝ} (hx : x∈XBox) (hy : y∈YBox) :
    HasDerivAt (fun u=>P u y) (G x y) x ∧ HasDerivAt (fun v=>P v x) (G y x) y ∧
    HasDerivAt (fun u=>G u y) (diag x y) x ∧ HasDerivAt (fun v=>G v x) (diag y x) y ∧
    HasDerivAt (fun v=>G x v) (cross x y) y ∧ HasDerivAt (fun u=>G y u) (cross y x) x := by
  obtain ⟨px,py,_,hxy,hhx,hhy⟩ := inputs hx hy
  have h : x*y<1 := by linarith only [hxy]
  have h' : y*x<1 := by rwa [mul_comm]
  exact ⟨partial_P (by linarith) h hhx,partial_P (by linarith) h' hhy,
    partial_diag (by linarith) h hhx,partial_diag (by linarith) h' hhy,
    partial_cross h,partial_cross h'⟩

theorem hessian_bounds {x y : ℝ} (hx : x∈XBox) (hy : y∈YBox) :
    1280≤diag x y ∧ 26≤diag y x ∧ (0≤cross x y ∧ cross x y≤177) ∧
      (0≤cross y x ∧ cross y x≤177) := by
  obtain ⟨xa,xb⟩ := x_coarse hx
  obtain ⟨ya,yb⟩ := y_coarse hy
  obtain ⟨px,py,hp,hc,hx1,hy1⟩ := inputs hx hy
  have hc' : x*y<1 := by linarith
  have hc'' : y*x<1 := by rwa [mul_comm]
  have Hx := diag_lower px (by norm_num : (0:ℝ)≤0.20153) xb ya hc' hx1
  have Hy := diag_lower py (by norm_num : (0:ℝ)≤0.01773) yb xa hc'' hy1
  have Hc := cross_bounds hp hc
  refine ⟨le_trans ?_ Hx,le_trans ?_ Hy,Hc,?_⟩
  · norm_num [f₂,ip]
  · norm_num [f₂,ip]
  · simpa [cross,mul_comm,mul_left_comm,mul_assoc] using Hc

private theorem faces {a b c d v : ℝ} (ha : 0≤a) (hab : a≤b) (hc : 0≤c)
    (hv : v∈Icc c d) (hbd : b*d<1) (hl : G a d<0) (hr : 0<G b c) :
    G a v<0 ∧ 0<G b v := by
  have hd := (hc.trans hv.1).trans hv.2
  have had := (mul_le_mul_of_nonneg_right hab hd).trans_lt hbd
  have hb := ha.trans hab
  have hbv := (mul_le_mul_of_nonneg_left hv.2 hb).trans_lt hbd
  exact ⟨(cross_monotone ha (hc.trans hv.1) hv.2 had).trans_lt hl,
    hr.trans_le (cross_monotone hb hc hv.1 hbv)⟩

private theorem continuity : ContinuousOn (fun z : ℝ×ℝ=>P z.1 z.2) (XBox ×ˢ YBox) := by
  intro z hz
  obtain ⟨px,py,_,hc,hx,hy⟩ := inputs hz.1 hz.2
  have h1 := (f_deriv (show -z.1<1 by linarith)).continuousAt
  have h2 := (f_deriv (show -z.2<1 by linarith)).continuousAt
  have h3 := (f_deriv (show z.1*z.2<1 by linarith)).continuousAt
  have h4 := (f_deriv hx).continuousAt
  have h5 := (f_deriv hy).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold P
  fun_prop

theorem exists_stationary_minimum :
    ∃ x∈XBox, ∃ y∈YBox, G x y=0 ∧ G y x=0 ∧ ∀ a∈XBox, ∀ b∈YBox, P x y≤P a b := by
  obtain ⟨ho,hp⟩ := box_order
  have hne : (XBox ×ˢ YBox).Nonempty :=
    ⟨(loX,loY),⟨le_rfl,ho.le⟩,⟨le_rfl,hp.le⟩⟩
  obtain ⟨z,hz,H⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne continuity
  have hx : z.1∈XBox := hz.1
  have hy : z.2∈YBox := hz.2
  have hm := isMinOn_iff.mp H
  have hmx : IsMinOn (fun x=>P x z.2) XBox z.1 :=
    isMinOn_iff.mpr fun x hx' => hm (x,z.2) ⟨hx',hy⟩
  have hmy : IsMinOn (fun y=>P y z.1) YBox z.2 := by
    apply isMinOn_iff.mpr
    intro y hy'
    rw [P_swap z.2 z.1,P_swap y z.1]
    exact hm (z.1,y) ⟨hx,hy'⟩
  have dx := derivatives hx hy
  have fx := faces (by norm_num [loX] : 0≤loX) ho.le (by norm_num [loY]) hy
    (by norm_num [hiX,hiY]) faceXlo faceXhi
  have fy := faces (by norm_num [loY] : 0≤loY) hp.le (by norm_num [loX]) hx
    (by norm_num [hiX,hiY]) faceYlo faceYhi
  refine ⟨z.1,hx,z.2,hy,min_coordinate_zero hx dx.1 hmx (fun h=>h ▸ fx.1) (fun h=>h ▸ fx.2),
    min_coordinate_zero hy dx.2.1 hmy (fun h=>h ▸ fy.1) (fun h=>h ▸ fy.2),?_⟩
  exact fun a ha b hb => hm (a,b) ⟨ha,hb⟩

theorem unique_stationary {x y a b : ℝ} (hx : x∈XBox) (hy : y∈YBox)
    (ha : a∈XBox) (hb : b∈YBox) (h1 : G x y=0) (h2 : G y x=0)
    (h3 : G a b=0) (h4 : G b a=0) : x=a ∧ y=b := by
  obtain ⟨p,hp,ep⟩ := secant_eq hx ha (fun t ht => (derivatives ht hy).2.2.1)
  obtain ⟨q,hq,eq⟩ := secant_eq hy hb (fun t ht => (derivatives ha ht).2.2.2.2.1)
  obtain ⟨r,hr,er⟩ := secant_eq hx ha (fun t ht => (derivatives ht hb).2.2.2.2.2)
  obtain ⟨s,hs,es⟩ := secant_eq hy hb (fun t ht => (derivatives hx ht).2.2.2.1)
  have w := secant_nonsingular (hessian_bounds hp hy).1 (hessian_bounds hx hs).2.1
    (hessian_bounds ha hq).2.2.1 (hessian_bounds hr hb).2.2.2
    (x:=a-x) (y:=b-y) (by linarith only [ep,eq,h1,h3]) (by linarith only [es,er,h2,h4])
  exact ⟨(sub_eq_zero.mp w.1).symm,(sub_eq_zero.mp w.2).symm⟩

theorem energy_enclosure {x y : ℝ} (hx : x∈XBox) (hy : y∈YBox) :
    lowEnergy < P x y ∧ P x y < highEnergy := by
  have hlx : 0≤loX := by norm_num [loX]
  have hly : 0≤loY := by norm_num [loY]
  have ux : hiX*hiY<1 := by norm_num [hiX,hiY]
  have hx' : 2*hiX^2-1<1 := by norm_num [hiX]
  have hy' : 2*hiY^2-1<1 := by norm_num [hiY]
  have h0x := hlx.trans hx.1
  have h0y := hly.trans hy.1
  have prodLo := mul_le_mul hx.1 hy.1 hly h0x
  have prodHi := mul_le_mul hx.2 hy.2 h0y (h0x.trans hx.2)
  have xl := pow_le_pow_left₀ hlx hx.1 2
  have xu := pow_le_pow_left₀ h0x hx.2 2
  have yl := pow_le_pow_left₀ hly hy.1 2
  have yu := pow_le_pow_left₀ h0y hy.2 2
  have upx := f_mono (neg_le_neg hx.1) (show -loX<1 by linarith)
  have upy := f_mono (neg_le_neg hy.1) (show -loY<1 by linarith)
  have lox := f_mono (neg_le_neg hx.2) (show -x<1 by linarith)
  have loy := f_mono (neg_le_neg hy.2) (show -y<1 by linarith)
  have upp := f_mono prodHi ux
  have lop := f_mono prodLo (prodHi.trans_lt ux)
  have upxx := f_mono (show 2*x^2-1≤2*hiX^2-1 by linarith only [xu]) hx'
  have upyy := f_mono (show 2*y^2-1≤2*hiY^2-1 by linarith only [yu]) hy'
  have loxx := f_mono (show 2*loX^2-1≤2*x^2-1 by linarith only [xl])
    (show 2*x^2-1<1 by linarith only [hx',xu])
  have loyy := f_mono (show 2*loY^2-1≤2*y^2-1 by linarith only [yl])
    (show 2*y^2-1<1 by linarith only [hy',yu])
  unfold P
  exact ⟨by linarith only [lowerSpec,lox,loy,lop,loxx,loyy],
    by linarith only [upperSpec,upx,upy,upp,upxx,upyy]⟩

def rootX := exists_stationary_minimum.choose
def rootY := exists_stationary_minimum.choose_spec.2.choose
def rootConfig := SphereFive.latitudes (-rootX) (-rootY)

theorem root_spec : rootX∈XBox ∧ rootY∈YBox ∧ G rootX rootY=0 ∧ G rootY rootX=0 ∧
    ∀ a∈XBox, ∀ b∈YBox, P rootX rootY≤P a b :=
  ⟨exists_stationary_minimum.choose_spec.1,exists_stationary_minimum.choose_spec.2.choose_spec⟩

theorem existsUnique_stationary : ∃! z : ℝ×ℝ,
    z.1∈XBox ∧ z.2∈YBox ∧ G z.1 z.2=0 ∧ G z.2 z.1=0 := by
  obtain ⟨hx,hy,h1,h2,_⟩ := root_spec
  refine ⟨(rootX,rootY),⟨hx,hy,h1,h2⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,h3,h4⟩
  exact Prod.ext_iff.mpr (unique_stationary ha hb hx hy h3 h4 h1 h2)

theorem rootConfig_value : SphereFive.onSphereDistinct rootConfig ∧
    FivePhysical.total FivePhysical.V rootConfig = P rootX rootY ∧
    lowEnergy < FivePhysical.total FivePhysical.V rootConfig ∧
    FivePhysical.total FivePhysical.V rootConfig < highEnergy := by
  obtain ⟨hx,hy,_⟩ := root_spec
  obtain ⟨_,_,_,_,h1,h2⟩ := inputs hx hy
  have hxx : rootX^2<1 := by linarith only [h1]
  have hyy : rootY^2<1 := by linarith only [h2]
  have he : FivePhysical.total FivePhysical.V rootConfig=P rootX rootY := by
    rw [rootConfig,FivePhysical.total_pairs _ _ hxx.le hyy.le,P_eq_pairs]
  refine ⟨SphereFive.valid _ _ (by simpa using hxx) (by simpa using hyy),he,?_⟩
  rw [he]
  exact energy_enclosure hx hy

theorem root_below_cutoff : FivePhysical.total FivePhysical.V rootConfig < 8.037909620208755 :=
  rootConfig_value.2.2.2.trans (by norm_num [highEnergy])

#print axioms existsUnique_stationary
#print axioms rootConfig_value
#print axioms root_below_cutoff

end FiveFiniteLocal
