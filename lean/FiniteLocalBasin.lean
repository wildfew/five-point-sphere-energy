import FiniteLocalRoot

open Set
namespace FiveFiniteLocal
noncomputable section

def CoreX := Icc (0.016735:ℝ) 0.018737
def CoreY := Icc (0.1965:ℝ) 0.2066

private def HessOK (x y : ℝ) := 0<diag x y ∧ (cross x y)^2 < diag x y*diag y x

private theorem cell {a b c d x y L M U : ℝ} (hx : x∈Icc a b) (hy : y∈Icc c d)
    (h₀ : 0≤a) (h₁ : 0≤c) (hb : 2*b^2-1<1) (hd : 2*d^2-1<1) (hp : b*d<1)
    (hL : 0<L) (hM : 0<M) (hU : U^2<L*M)
    (la : L≤2*f₂ (-b)+4*c^2*f₂ (a*c)) (lc : M≤2*f₂ (-d)+4*a^2*f₂ (a*c))
    (ub : 4*f₁ (b*d)+4*(b*d)*f₂ (b*d)≤U) : HessOK x y := by
  have hx0 := h₀.trans hx.1
  have hy0 := h₁.trans hy.1
  have hg := mul_le_mul hx.1 hy.1 h₁ hx0
  have hh := mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)
  have xy := hh.trans_lt hp
  have lx := pow_le_pow_left₀ h₀ hx.1 2
  have ly := pow_le_pow_left₀ h₁ hy.1 2
  have hxx : 2*x^2-1<1 := by linarith only [pow_le_pow_left₀ hx0 hx.2 2,hb]
  have hyy : 2*y^2-1<1 := by linarith only [pow_le_pow_left₀ hy0 hy.2 2,hd]
  have ha1 := f₂_mono (neg_le_neg hx.2) (show -x<1 by linarith)
  have ha2 := f₂_mono (neg_le_neg hy.2) (show -y<1 by linarith)
  have hfg := f₂_mono hg xy
  have hposg := f₂_nonneg (hg.trans_lt xy)
  have fay := mul_le_mul ly hfg hposg (sq_nonneg y)
  have fax := mul_le_mul lx hfg hposg (sq_nonneg x)
  have left : L≤diag x y := by
    unfold diag
    linarith only [la,ha1,fay,f₁_nonneg hxx,mul_nonneg (sq_nonneg x) (f₂_nonneg hxx)]
  have right : M≤diag y x := by
    unfold diag
    rw [mul_comm y x]
    linarith only [lc,ha2,fax,f₁_nonneg hyy,mul_nonneg (sq_nonneg y) (f₂_nonneg hyy)]
  have hc : 0≤cross x y := by
    unfold cross; linarith only [f₁_nonneg xy,mul_nonneg (mul_nonneg hx0 hy0) (f₂_nonneg xy)]
  have hub : cross x y≤U := by
    have H := mul_le_mul hh (f₂_mono hh hp) (f₂_nonneg xy)
      (mul_nonneg (hx0.trans hx.2) (hy0.trans hy.2))
    unfold cross
    linarith only [H,f₁_mono hh hp,ub]
  exact ⟨hL.trans_le left,(pow_le_pow_left₀ hc hub 2).trans_lt
    (hU.trans_le (mul_le_mul left right hM.le (hL.le.trans left)))⟩

private theorem hessian_positive {x y : ℝ} (hx : x∈CoreX) (hy : y∈CoreY) : HessOK x y := by
  rcases le_total x 0.017736 with h|h <;> rcases le_total y 0.20155 with k|k
  · apply cell (a:=0.016735) (b:=0.017736) (c:=0.1965) (d:=0.20155)
      (L:=1331) (M:=26.3) (U:=176.1) ⟨hx.1,h⟩ ⟨hy.1,k⟩ <;> norm_num [f₁,f₂,ip]
  · apply cell (a:=0.016735) (b:=0.017736) (c:=0.20155) (d:=0.2066)
      (L:=1347) (M:=25.1) (U:=177.6) ⟨hx.1,h⟩ ⟨k,hy.2⟩ <;> norm_num [f₁,f₂,ip]
  · apply cell (a:=0.017736) (b:=0.018737) (c:=0.1965) (d:=0.20155)
      (L:=1277) (M:=26.6) (U:=179.5) ⟨h,hx.2⟩ ⟨hy.1,k⟩ <;> norm_num [f₁,f₂,ip]
  · apply cell (a:=0.017736) (b:=0.018737) (c:=0.20155) (d:=0.2066)
      (L:=1294) (M:=25.4) (U:=181.1) ⟨h,hx.2⟩ ⟨k,hy.2⟩ <;> norm_num [f₁,f₂,ip]

private theorem quad_pos {A B D v w : ℝ} (hA : 0<A) (hd : B^2<A*D)
    (hn : v≠0 ∨ w≠0) : 0 < A*v^2+2*B*v*w+D*w^2 := by
  by_cases hw : w=0
  · have hv : v≠0 := hn.resolve_right (not_not_intro hw)
    simpa [hw] using mul_pos hA (sq_pos_of_ne_zero hv)
  · have he : A*(A*v^2+2*B*v*w+D*w^2)=(A*v+B*w)^2+(A*D-B^2)*w^2 := by ring
    have H : 0 < A*(A*v^2+2*B*v*w+D*w^2) := by
      rw [he]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero hw))
    exact pos_of_mul_pos_right H hA.le

private theorem derivAlongG {X Y : ℝ → ℝ} {t v w : ℝ}
    (hx : HasDerivAt X v t) (hy : HasDerivAt Y w t)
    (h₁ : -(X t)<1) (h₂ : X t*Y t<1) (h₃ : 2*(X t)^2-1<1) :
    HasDerivAt (fun s=>G (X s) (Y s)) (diag (X t) (Y t)*v+cross (X t) (Y t)*w) t := by
  have ha := (f₁_deriv h₁).comp t hx.neg
  have hb := (f₁_deriv h₂).comp t (hx.mul hy)
  have hc := (f₁_deriv h₃).comp t (((hx.pow 2).const_mul 2).sub_const 1)
  convert ((ha.const_mul (-2)).add ((hy.const_mul 4).mul hb)).add ((hx.const_mul 4).mul hc) using 1
  simp [diag,cross]
  ring

private theorem derivAlongP {X Y : ℝ → ℝ} {t v w : ℝ}
    (hx : HasDerivAt X v t) (hy : HasDerivAt Y w t)
    (h₁ : -(X t)<1) (h₄ : -(Y t)<1) (h₂ : X t*Y t<1) (h₃ : 2*(X t)^2-1<1)
    (h₅ : 2*(Y t)^2-1<1) :
    HasDerivAt (fun s=>P (X s) (Y s)) (G (X t) (Y t)*v+G (Y t) (X t)*w) t := by
  have ha := (f_deriv h₁).comp t hx.neg
  have hb := (f_deriv h₄).comp t hy.neg
  have hc := (f_deriv h₂).comp t (hx.mul hy)
  have hd := (f_deriv h₃).comp t (((hx.pow 2).const_mul 2).sub_const 1)
  have he := (f_deriv h₅).comp t (((hy.pow 2).const_mul 2).sub_const 1)
  convert ((((ha.const_mul 2).add (hb.const_mul 2)).add (hc.const_mul 4)).add hd).add he using 1
  simp [G,show Y t*X t=X t*Y t by ring]
  ring

private def seg (x a t : ℝ) := (1-t)*x+t*a

private theorem seg_mem {x a t l r : ℝ} (hx : x∈Icc l r) (ha : a∈Icc l r)
    (ht : t∈Icc (0:ℝ) 1) : seg x a t∈Icc l r := by
  simpa only [seg,smul_eq_mul] using
    (convex_Icc l r) hx ha (sub_nonneg.mpr ht.2) ht.1 (show (1-t)+t=1 by ring)

private theorem seg_deriv (x a t : ℝ) : HasDerivAt (seg x a) (a-x) t := by
  convert ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const x).add
    ((hasDerivAt_id t).mul_const a)) using 1
  ring

private theorem valid {x y : ℝ} (hx : x∈CoreX) (hy : y∈CoreY) :
    -x<1 ∧ -y<1 ∧ x*y<1 ∧ 2*x^2-1<1 ∧ 2*y^2-1<1 := by
  obtain ⟨x0,x1⟩ := hx
  obtain ⟨y0,y1⟩ := hy
  have h0x : 0≤x := by linarith only [x0]
  have h0y : 0≤y := by linarith only [y0]
  have hh := mul_le_mul x1 y1 h0y (by norm_num)
  have h1 := pow_le_pow_left₀ h0x x1 2
  have h2 := pow_le_pow_left₀ h0y y1 2
  exact ⟨by linarith,by linarith,by linarith only [hh],by linarith only [h1],by linarith only [h2]⟩

/-- Every stationary point in the full two-depth rectangle strictly beats
every different point of that same rectangle. -/
theorem core_stationary_strict {x y a b : ℝ} (hx : x∈CoreX) (hy : y∈CoreY)
    (ha : a∈CoreX) (hb : b∈CoreY) (h₁ : G x y=0) (h₂ : G y x=0)
    (hne : a≠x ∨ b≠y) : P x y < P a b := by
  let X := seg x a
  let Y := seg y b
  let v := a-x
  let w := b-y
  let E := fun t=>P (X t) (Y t)
  let D := fun t=>G (X t) (Y t)*v+G (Y t) (X t)*w
  let S := fun t=>diag (X t) (Y t)*v^2+2*cross (X t) (Y t)*v*w+diag (Y t) (X t)*w^2
  have inside {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : X t∈CoreX ∧ Y t∈CoreY :=
    ⟨seg_mem hx ha ht,seg_mem hy hb ht⟩
  have de (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt E (D t) t := by
    obtain ⟨xt,yt⟩ := inside ht
    obtain ⟨p,q,r,s,k⟩ := valid xt yt
    exact derivAlongP (seg_deriv x a t) (seg_deriv y b t) p q r s k
  have ds (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt D (S t) t := by
    obtain ⟨xt,yt⟩ := inside ht
    obtain ⟨p,q,r,s,k⟩ := valid xt yt
    have d1 := derivAlongG (seg_deriv x a t) (seg_deriv y b t) p r s
    have d2 := derivAlongG (seg_deriv y b t) (seg_deriv x a t) q (by simpa [mul_comm] using r) k
    have hcross : cross (Y t) (X t)=cross (X t) (Y t) := by simp [cross,mul_comm,mul_left_comm,mul_assoc]
    convert (d1.mul_const v).add (d2.mul_const w) using 1
    change S t=(diag (X t) (Y t)*v+cross (X t) (Y t)*w)*v+
      (diag (Y t) (X t)*w+cross (Y t) (X t)*v)*w
    rw [hcross]
    dsimp only [S]; ring
  have pos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<S t := by
    obtain ⟨xt,yt⟩ := inside ht
    obtain ⟨hA,hDet⟩ := hessian_positive xt yt
    apply quad_pos hA hDet
    exact hne.imp sub_ne_zero.mpr sub_ne_zero.mpr
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope E D (show (0:ℝ)<1 by norm_num)
    (fun j hj => (de j hj).continuousAt.continuousWithinAt)
    (fun j hj => de j (Ioo_subset_Icc_self hj))
  obtain ⟨j,hj,hd⟩ := secant_eq (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))
    (Ioo_subset_Icc_self ht) ds
  have D0 : D 0=0 := by simp [D,X,Y,seg,h₁,h₂]
  have E0 : E 0=P x y := by simp [E,X,Y,seg]
  have E1 : E 1=P a b := by simp [E,X,Y,seg]
  rw [D0,sub_zero,sub_zero] at hd
  have Dt : 0<D t := hd ▸ mul_pos (pos j hj) ht.1
  rw [he,E1,E0] at Dt
  simpa using Dt

theorem root_in_core : rootX∈CoreX ∧ rootY∈CoreY := by
  obtain ⟨hx,hy,_⟩ := root_spec
  obtain ⟨xa,xb⟩ := x_coarse hx
  obtain ⟨ya,yb⟩ := y_coarse hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem core_strict_minimum {x y : ℝ} (hx : x∈CoreX) (hy : y∈CoreY)
    (hne : x≠rootX ∨ y≠rootY) : P rootX rootY < P x y := by
  obtain ⟨_,_,h₁,h₂,_⟩ := root_spec
  exact core_stationary_strict root_in_core.1 root_in_core.2 hx hy h₁ h₂ hne

theorem core_minimum {x y : ℝ} (hx : x∈CoreX) (hy : y∈CoreY) :
    P rootX rootY ≤ P x y ∧ (P x y=P rootX rootY ↔ x=rootX ∧ y=rootY) := by
  by_cases h : x=rootX ∧ y=rootY
  · simp [h.1,h.2]
  · have hh := core_strict_minimum hx hy (not_and_or.mp h)
    exact ⟨hh.le,iff_of_false hh.ne' h⟩

theorem core_unique_stationary {x y : ℝ} (hx : x∈CoreX) (hy : y∈CoreY)
    (h₁ : G x y=0) (h₂ : G y x=0) : x=rootX ∧ y=rootY := by
  by_contra! h
  have h' : rootX≠x ∨ rootY≠y := by tauto
  exact (not_lt_of_ge (core_minimum hx hy).1) (core_stationary_strict hx hy
    root_in_core.1 root_in_core.2 h₁ h₂ h')

#print axioms core_strict_minimum
#print axioms core_minimum
#print axioms core_unique_stationary

end
end FiveFiniteLocal
