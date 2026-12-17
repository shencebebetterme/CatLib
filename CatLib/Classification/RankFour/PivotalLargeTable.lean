/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:52:27 +08:00
-/
module

public import CatLib.Classification.RankFour.PivotalDeterminant
public import CatLib.Classification.RankFour.CubicDiscriminant

/-! # Excluding the large self-dual character table -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open scoped Classical Matrix

/-- Cramer's rule in the two remaining columns of a normalized zero-eigenvalue row. -/
private theorem zero_row_rational {b c m n : ℤ} {u v : ℝ}
    (unit : 1+(b:ℝ)*u+c*v=0) (zero : (m:ℝ)*u+n*v=0) (nonzero : m≠0 ∨ n≠0) :
    (∃ q : ℚ, u=(q:ℝ)) ∧ (∃ q : ℚ, v=(q:ℝ)) := by
  let D := b*n-c*m
  have Dnz : D≠0 := by
    intro bad
    have det : (b:ℝ)*n-c*m=0 := by exact_mod_cast bad
    have hm : (m:ℝ)=0 := by linear_combination (m:ℝ)*unit-(b:ℝ)*zero+v*det
    have hn : (n:ℝ)=0 := by linear_combination (n:ℝ)*unit-(c:ℝ)*zero-u*det
    exact nonzero.elim (fun h => h (by exact_mod_cast hm)) (fun h => h (by exact_mod_cast hn))
  have d : (D:ℝ)≠0 := by exact_mod_cast Dnz
  constructor
  · refine ⟨-(n:ℚ)/D,?_⟩
    push_cast
    apply (eq_div_iff d).mpr
    dsimp [D]
    push_cast
    linear_combination (n:ℝ)*unit-(c:ℝ)*zero
  · refine ⟨(m:ℚ)/D,?_⟩
    push_cast
    apply (eq_div_iff d).mpr
    dsimp [D]
    push_cast
    linear_combination (b:ℝ)*zero-(m:ℝ)*unit

private theorem entry_integer {P : Parameters} {row : Fin 4 → ℝ} (hc : P.IsCharacter row)
    (i : Fin 4) (q : ℚ) (val : row i=(q:ℝ)) : ∃ n : ℤ,row i=(n:ℝ) := by
  let w (j) : ℂ := row j
  have cp : P.IsCharacter w := ⟨by simp [w,hc.1],fun j k => by
    dsimp [w]; exact_mod_cast hc.2 j k⟩
  have alg := cp.integral i
  change IsIntegral ℤ ((row i : ℝ):ℂ) at alg
  rw [val] at alg
  norm_cast at alg
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp alg)
  exact ⟨n,val.trans (by exact_mod_cast hn.symm)⟩

/-- A normalized row killing the largest simple is integer-valued unless the
lower two-by-two block vanishes. Applying Cramer's rule avoids assumptions
on a splitting field or its Galois group. -/
theorem zero_row_integers {P : Parameters} {w : Fin 4 → ℝ} (hc : P.IsCharacter w)
    (kill : w 1 = 0) (block : P.d≠0 ∨ P.e≠0 ∨ P.f≠0) :
    (∃ n : ℤ, w 2=(n:ℝ)) ∧ (∃ n : ℤ, w 3=(n:ℝ)) := by
  have h₁ := hc.2 1 1
  have h₂ := hc.2 1 2
  have h₃ := hc.2 1 3
  simp [tensor,selfDualTable,Fin.sum_univ_four,kill,hc.1,Matrix.cons_val] at h₁ h₂ h₃
  have s : (∃ q : ℚ, w 2=(q:ℝ)) ∧ (∃ q : ℚ, w 3=(q:ℝ)) := by
    rcases block with g | g | g
    · exact zero_row_rational (b:=P.b) (c:=P.c) (m:=P.d) (n:=P.e) h₁.symm h₂.symm (Or.inl g)
    · exact zero_row_rational (b:=P.b) (c:=P.c) (m:=P.d) (n:=P.e) h₁.symm h₂.symm (Or.inr g)
    · exact zero_row_rational (b:=P.b) (c:=P.c) (m:=P.e) (n:=P.f) h₁.symm h₃.symm (Or.inr g)
  exact ⟨s.1.elim (entry_integer hc 2),s.2.elim (entry_integer hc 3)⟩

/-- The conjugate values in the cubic case are both below minus one half. -/
private theorem cubic_entry_small {u v c s : ℝ} (hc : 0≤c) (hc' : c≤1) (hs : 0≤s)
    (small : |v|<1/2) (deg : 1+v^2+u^2+(u+1)^2<4)
    (quad : u^2=1+c*v+s*(2*u+1)) : u < -1/2 := by
  by_contra! h
  have vpos := (abs_lt.mp small).1
  have cv : -1/2<c*v := by
    rcases le_total 0 v with neg | neg
    · linarith only [mul_nonneg hc neg]
    · linarith only [mul_le_mul_of_nonpos_right hc' neg,vpos]
  have ul : 1/2<u^2 := by
    linarith only [quad,cv,mul_nonneg hs (show 0≤2*u+1 by linarith)]
  have bound : 1/2<u := by
    by_contra! b
    nlinarith only [ul,mul_nonneg (sub_nonneg.mpr b) (show 0≤u+1/2 by linarith)]
  nlinarith only [deg,ul,bound,sq_nonneg v]

/-- The trace of multiplication by the smaller remaining simple rules out
the normalized row (1,0,1,-1) in the large case. -/
theorem exclude_large_cubic_row {P : Parameters} {d : Fin 4 → ℝ}
    (R : P.RealCharacterFrame d) {t : ℝ} (large : 60≤t)
    (dims : R.degree 0=t^2) (dc : ∀ j, 0≤d j)
    (positive : ∀ i j k, 0≤P.tensor i j k)
    (small : ∀ a≠0, |R.row a 1|<1/2) (deg : ∀ a≠0, R.degree a<4)
    (dominance : t^2-d 1^2<7*t/2)
    (a : Fin 4) (an : a≠0) (ax : R.row a 1=0) (ay : R.row a 2=1) (az : R.row a 3= -1) :
    False := by
  have rc := R.character a
  have dp : P.IsCharacter d := R.first ▸ R.character 0
  have coords (j : Fin 4) (ne : j≠a) : R.row j 3=R.row j 2+1 := by
    have h := R.row_orthogonal ne
    simp only [dotProduct,Fin.sum_univ_four,(R.character j).1,rc.1,ax,ay,az] at h
    linarith only [h]
  have d3 := coords 0 an.symm
  rw [R.first] at d3
  have xy := dp.2 1 2
  have yy := dp.2 2 2
  have rxy := rc.2 1 2
  have ryy := rc.2 2 2
  have ryz := rc.2 2 3
  simp [tensor,selfDualTable,Fin.sum_univ_four,rc.1,ax,ay,az,Matrix.cons_val] at rxy ryy ryz
  have e : (P.e:ℝ)=P.d := by linarith only [rxy]
  have h : (P.h:ℝ)=P.g := by linarith only [ryy]
  have i : (P.i:ℝ)=P.g+1 := by linarith only [ryz,h]
  simp [tensor,selfDualTable,Fin.sum_univ_four,dp.1,Matrix.cons_val,e,h,d3] at xy yy
  have dim := dims
  simp only [RealCharacterFrame.degree,R.first,Fin.sum_univ_four,dp.1,one_pow,d3] at dim
  have cx : 0≤(P.d:ℝ) := by exact_mod_cast positive 1 2 2
  have gs : 0≤(P.g:ℝ) := by exact_mod_cast positive 2 2 2
  have xt : t-4<d 1 := (sq_lt_sq₀ (by linarith) (dc 1)).mp (by nlinarith only [dominance,large])
  have cod : (P.d:ℝ)<2 := by
    by_contra! two
    nlinarith only [mul_nonneg (sub_nonneg.mpr two) (dc 1),
      yy,mul_nonneg gs (dc 2),gs,dim,dominance,xt,large,dc 2]
  have cod' : P.d≤1 := by
    have lt : P.d<2 := by exact_mod_cast cod
    omega
  have maxc : (P.d:ℝ)≤1 := by exact_mod_cast cod'
  have gap : 2*d 2+1 < d 1 := by
    apply (sq_lt_sq₀ (by linarith only [dc 2]) (dc 1)).mp
    nlinarith only [dim,dominance,large,
      mul_nonneg (show 0≤t-60 by linarith) (show 0≤t+40 by linarith)]
  have diff : d 2-(P.b:ℝ)<1 := by
    have eq : d 1*(d 2-P.b)=P.d*(2*d 2+1) := by linarith only [xy]
    have bound := mul_le_mul_of_nonneg_right maxc (show 0≤2*d 2+1 by linarith only [dc 2])
    by_contra! one
    nlinarith only [eq,bound,gap,mul_nonneg (dc 1) (sub_nonneg.mpr one)]
  have bound (j : Fin 4) (n : j≠0) (ne : j≠a) : R.row j 2 < -1/2 := by
    have eq := (R.character j).2 2 2
    simp [tensor,selfDualTable,Fin.sum_univ_four,(R.character j).1,Matrix.cons_val,h,coords j ne] at eq
    have f := deg j n
    simp only [RealCharacterFrame.degree,Fin.sum_univ_four,(R.character j).1,one_pow,coords j ne] at f
    apply cubic_entry_small cx maxc gs (small j n) f
    nlinarith only [eq]
  have trace := R.trace_eq_sum 2
  simp [Fin.sum_univ_four,tensor,selfDualTable,Matrix.cons_val,R.first,i] at trace
  fin_cases a
  · exact an rfl
  · change R.row 1 2=1 at ay
    rw [ay] at trace
    linarith only [trace,diff,gs,bound 2 (by decide) (by decide),bound 3 (by decide) (by decide)]
  · change R.row 2 2=1 at ay
    rw [ay] at trace
    linarith only [trace,diff,gs,bound 1 (by decide) (by decide),bound 3 (by decide) (by decide)]
  · change R.row 3 2=1 at ay
    rw [ay] at trace
    linarith only [trace,diff,gs,bound 1 (by decide) (by decide),bound 2 (by decide) (by decide)]

/-- Vanishing of the lower block would give two distinct dimension-one simples
whose product has no possible summand. -/
private theorem exclude_zero_block {P : Parameters} {d : Fin 4 → ℝ}
    (R : P.RealCharacterFrame d) (dc : ∀ i, 1≤d i) (pos : ∀ i j k, 0≤P.tensor i j k)
    (deg : ∀ a≠0,R.degree a<4) (hd : P.d=0) (he : P.e=0) (hf : P.f=0) : False := by
  obtain ⟨a,an,vx⟩ : ∃ a : Fin 4,a≠0 ∧ R.row a 1≠0 := by
    by_contra! vanish
    have eq := R.column_pair 0 1
    simp only [Fin.sum_univ_four,vanish 1 (by decide),vanish 2 (by decide),vanish 3 (by decide),
      mul_zero,zero_div,add_zero,R.first] at eq
    have nz : d 0 * d 1 / R.degree 0 ≠ 0 := (div_pos (mul_pos (by linarith [dc 0]) (by linarith [dc 1]))
      (R.degree_pos 0)).ne'
    exact nz (eq.trans (by norm_num))
  have chi {v : Fin 4 → ℝ} (hv : P.IsCharacter v) (nonzero : v 1≠0) :
      v 2=(P.b:ℝ) ∧ v 3=(P.c:ℝ) := by
    have xy := hv.2 1 2
    have xz := hv.2 1 3
    simp [tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,hd,he,hf] at xy xz
    exact ⟨mul_left_cancel₀ nonzero (xy.trans (mul_comm ..)),mul_left_cancel₀ nonzero (xz.trans (mul_comm ..))⟩
  have chd : P.IsCharacter d := R.first ▸ R.character 0
  have g₀ := chi chd (by linarith [dc 1])
  have ga := chi (R.character a) vx
  have f := deg a an
  simp only [RealCharacterFrame.degree,Fin.sum_univ_four,(R.character a).1,one_pow,ga.1,ga.2] at f
  have oneb : P.b=1 := by
    have low : (1:ℝ)≤P.b := g₀.1 ▸ dc 2
    have b : (1:ℤ)≤P.b := by exact_mod_cast low
    by_contra! h
    have h2 : (2:ℝ)≤P.b := by exact_mod_cast (show (2:ℤ)≤P.b by omega)
    nlinarith only [sq_le_sq₀ (by norm_num) (by linarith only [h2]) |>.mpr h2,
      sq_nonneg (P.c:ℝ),sq_nonneg (R.row a 1),f]
  have onec : P.c=1 := by
    have low : (1:ℝ)≤P.c := g₀.2 ▸ dc 3
    have b : (1:ℤ)≤P.c := by exact_mod_cast low
    by_contra! h
    have h2 : (2:ℝ)≤P.c := by exact_mod_cast (show (2:ℤ)≤P.c by omega)
    nlinarith only [sq_le_sq₀ (by norm_num) (by linarith only [h2]) |>.mpr h2,
      sq_nonneg (P.b:ℝ),sq_nonneg (R.row a 1),f]
  obtain ⟨dy,dz⟩ := g₀
  simp only [oneb,onec,Int.cast_one] at dy dz
  have yy := chd.2 2 2
  have zz := chd.2 3 3
  have yz := chd.2 2 3
  simp [tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,hd,he,hf,dy,dz,chd.1] at yy zz yz
  have g : (0:ℝ)≤P.g := by exact_mod_cast pos 2 2 2
  have j : (0:ℝ)≤P.j := by exact_mod_cast pos 3 3 3
  linarith only [g,j,yy,zz,yz]

/-- Short moments give the uniform 3600 bound for a positive real character
of a categorified self-dual table. The simple labels are ordered by dimension,
with the largest first and the other two in increasing order. -/
theorem degree_lt_3600_of_short_moments {P : Parameters} {d : Fin 4 → ℝ}
    (R : P.RealCharacterFrame d) (dc : ∀ i,1≤d i) (pos : ∀ i j k, 0≤P.tensor i j k)
    (yz : d 2≤d 3) (zx : d 3≤d 1)
    (short₂ : 9*R.degree 0*(∑ a,((R.degree a)⁻¹)^2)≤3*R.degree 0+4+2*(∑ i,d i))
    (short₃ : 36*R.degree 0*(∑ a,((R.degree a)⁻¹)^2)≤
       10*R.degree 0+16+8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ))) :
    R.degree 0<3600 := by
  by_contra! bad
  let t := Real.sqrt (R.degree 0)
  have dim : R.degree 0=t^2 := (Real.sq_sqrt (R.degree_pos 0).le).symm
  have large : 60≤t := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by linarith only [dim,bad])
  rw [dim] at short₂ short₃
  have dc' (j) : 0≤d j := le_trans zero_le_one (dc j)
  obtain ⟨sing,small,interval,dom⟩ := pivotal_singular_column R large dim dc' (yz.trans zx) zx short₂ short₃
  by_cases block : P.d≠0 ∨ P.e≠0 ∨ P.f≠0
  · obtain ⟨a,_,ax⟩ := Finset.prod_eq_zero_iff.mp sing
    have an : a≠0 := by rintro rfl; rw [R.first] at ax; linarith only [ax,dc 1]
    obtain ⟨⟨u,uy⟩,⟨v,vz⟩⟩ := zero_row_integers (R.character a) ax block
    obtain ⟨lo,hi⟩ := interval a an
    simp only [RealCharacterFrame.degree,Fin.sum_univ_four,(R.character a).1,one_pow,ax,zero_pow (by decide : 2≠0),
      add_zero,uy,vz] at lo hi
    have left : (1:ℤ)<u^2+v^2 := by exact_mod_cast (by linarith only [lo] : (1:ℝ)<(u:ℝ)^2+(v:ℝ)^2)
    have right : u^2+v^2<(3:ℤ) := by exact_mod_cast (by linarith only [hi] : (u:ℝ)^2+(v:ℝ)^2<3)
    have ui : -1≤u ∧ u≤1 := by
      constructor <;> by_contra! hu
      · nlinarith only [sq_nonneg v,right,mul_nonneg (show 0≤-u-2 by omega) (show 0≤-u+2 by omega)]
      · nlinarith only [sq_nonneg v,right,mul_nonneg (show 0≤u-2 by omega) (show 0≤u+2 by omega)]
    have vi : -1≤v ∧ v≤1 := by
      constructor <;> by_contra! hv
      · nlinarith only [sq_nonneg u,right,mul_nonneg (show 0≤-v-2 by omega) (show 0≤-v+2 by omega)]
      · nlinarith only [sq_nonneg u,right,mul_nonneg (show 0≤v-2 by omega) (show 0≤v+2 by omega)]
    have ort := R.row_orthogonal an
    have one : d 0=1 := R.first ▸ (R.character 0).1
    simp only [dotProduct,Fin.sum_univ_four,R.first,(R.character a).1,one,ax,uy,vz] at ort
    have cases : (u=1 ∧ v= -1) := by
      obtain ⟨_,_⟩ := ui
      obtain ⟨_,_⟩ := vi
      interval_cases u <;> interval_cases v <;>
        (try norm_num at left) <;> (try norm_num at ort) <;> (try norm_num) <;> linarith only [ort,dc 2,dc 3,yz]
    apply exclude_large_cubic_row R large dim dc' pos small (fun j hj => (interval j hj).2) dom a an ax
    · simpa [cases.1] using uy
    · simpa [cases.2] using vz
  · push Not at block
    exact exclude_zero_block R dc pos (fun j hj => (interval j hj).2) block.1 block.2.1 block.2.2

end CatLib.RankFour.Parameters
