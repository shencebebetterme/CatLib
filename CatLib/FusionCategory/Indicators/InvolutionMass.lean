/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:58:51 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure
public import CatLib.NumberTheory.InvolutionMoment

/-! # Coupled restriction inequalities for an invertible involution -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

private theorem pair_sum {J M : Type*} [DecidableEq J] [AddCommMonoid M]
    {S : Finset J} {a b : J} (ha : a∈S) (hb : b∈S) (ne : a≠b) (f : J → M)
    (hz : ∀ j∈S, j≠a → j≠b → f j=0) : ∑ j∈S,f j=f a+f b := by
  rw [← Finset.sum_pair ne]
  have sub : ({a,b} : Finset J) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hb
  apply (Finset.sum_subset sub _).symm
  intro j hj out
  exact hz j hj (by rintro rfl;simp at out) (by rintro rfl;simp at out)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- DPP Proposition 3.2, inequality (3.11). When induction of g has two
additional constituents and its twist-one deficit is one, one extra row
restricts exactly to g and the other has dimension half the global dimension. -/
theorem involution_coupled_mass (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ)
    {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (pos : ∀ j, 0<d j) (g i : SimpleClass C) (gu : g≠fusionUnitClass ℂ)
    (iu : i≠fusionUnitClass ℂ) (ig : i≠g) (dg : d g=1) (self : Nonempty (g.rep ≅ g.repᘁ)) :
    let M (x : SimpleClass C) (b : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) x b
    let L := inducedUnitSupport (C:=C)
    let W (x : SimpleClass C) := ∑ b∈L, (M x b:ℝ)*restrictedDimension d b
    let Q (x y : SimpleClass C) := ∑ b∈Lᶜ, M x b * M y b
    let D := ∑ j,d j^2
    Q g g=2 → D/2-W g=1 → 0<W g → 2*W i+D*(Q g i:ℝ)≤D*(d i+1) := by
  intro M L W Q D gram deficit low
  let dim := restrictedDimension d
  let r := ribbonCenterOfSpherical ℂ p hs
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let w (x : SimpleClass C) (b : SimpleClass (Center C)) := (M x b:ℝ)*dim b
  have lp {b} (hb : b∈L) : z b=1 := by
    simp [z,inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb]
  have gram2 : ∑ b∈Lᶜ,M g b^2=2 := by simpa [Q,pow_two] using gram
  obtain ⟨a,ha,b,hb,ab,ma,mb,support⟩ := two_rows_of_sum_square_two _ _ gram2
  have decomp (f : SimpleClass (Center C) → ℝ) :
      (∑ j,w g j*f j)=(∑ j∈L,w g j*f j)+dim a*f a+dim b*f b := by
    rw [←L.sum_add_sum_compl,pair_sum ha hb ab _ (fun j hj ja jb => by simp [w,support j hj ja jb])]
    simp [w,ma,mb,add_assoc]
  have posdim (j) (one : M g j=1) : 0<dim j := by
    have lb := Finset.single_le_sum (f:=fun x => (M x j:ℝ)*d x)
      (fun x _ => mul_nonneg (Nat.cast_nonneg _) (pos _).le) (Finset.mem_univ g)
    change _ ≤ dim j at lb
    rw [one,Nat.cast_one,one_mul,dg] at lb
    linarith
  obtain ⟨_,circ,tot,first,second⟩ := inducedSimple_real_moments p hs σ val (fun j => (pos j).le) g gu
  change ∑ j,w g j=d g*D at tot
  change ∑ j,w g j*(z j).re=0 at first
  change ∑ j,w g j*(z j^2).re=D*(σ (secondIndicator p g.rep)).re at second
  have eq0 := decomp (fun _ => 1)
  simp only [mul_one] at eq0
  rw [tot,dg,one_mul] at eq0
  have eq1 := decomp (fun j => (z j).re)
  have eq2 := decomp (fun j => (z j^2).re)
  have low1 : (∑ j∈L,w g j*(z j).re)=W g := Finset.sum_congr rfl fun j hj => by simp [lp hj,w,dim]
  have low2 : (∑ j∈L,w g j*(z j^2).re)=W g := Finset.sum_congr rfl fun j hj => by simp [lp hj,w,dim]
  rw [low1,first] at eq1
  rw [low2,second] at eq2
  have signs := secondIndicator_selfDual p g.rep self.some
  have eq2' : W g+dim a*(z a^2).re+dim b*(z b^2).re=D ∨
      W g+dim a*(z a^2).re+dim b*(z b^2).re= -D := by
    rcases signs with sign | sign
    · exact Or.inl (by simpa [sign] using eq2.symm)
    · exact Or.inr (by simpa [sign] using eq2.symm)
  obtain ⟨s,t,hsL,htL,st,ms,mt,out,ds,dt,ts⟩ :
      ∃ s t, s∈Lᶜ ∧ t∈Lᶜ ∧ s≠t ∧ M g s=1 ∧ M g t=1 ∧
        (∀ j∈Lᶜ, j≠s → j≠t → M g j=0) ∧ dim s=1 ∧ dim t=D/2 ∧ z t= -1 := by
    rcases involution_extra_row_dimensions low (posdim a ma) (posdim b mb) (circ a) (circ b)
        deficit eq0.symm eq1.symm eq2' with ⟨sa,_,tb,zt⟩ | ⟨sb,_,ta,zt⟩
    · exact ⟨a,b,ha,hb,ab,ma,mb,support,sa,tb,zt⟩
    · exact ⟨b,a,hb,ha,ab.symm,mb,ma,fun j hj h1 h2 => support j hj h2 h1,sb,ta,zt⟩
  have mi : M i s=0 := by
    have part := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x => (M x s:ℝ)*d x)
      (Finset.subset_univ ({i,g} : Finset _)) (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (pos _).le)
    rw [Finset.sum_pair ig] at part
    change _ ≤ dim s at part
    rw [ds,ms,Nat.cast_one,one_mul,dg] at part
    by_contra ne
    have pp : 0<(M i s:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne)
    linarith only [part,mul_pos pp (pos i)]
  have qi : Q g i=M i t := by
    change (∑ j∈Lᶜ,M g j*M i j)=_
    rw [pair_sum hsL htL st (fun j => M g j*M i j)
      (fun j hj ja jb => by rw [out j hj ja jb,zero_mul]),ms,mt,mi]
    simp
  obtain ⟨nn,_,itot,_,isec⟩ := inducedSimple_real_moments p hs σ val (fun j => (pos j).le) i iu
  change ∑ j,w i j=d i*D at itot
  change ∑ j,w i j*(z j^2).re=D*(σ (secondIndicator p i.rep)).re at isec
  let f (j : SimpleClass (Center C)) := w i j*(1+(z j^2).re)
  have nonnegative (j) : 0≤f j := by
    have nz : ‖z j^2‖=1 := by rw [norm_pow,circ j,one_pow]
    have le := (abs_le.mp (Complex.abs_re_le_norm (z j^2))).1
    rw [nz] at le
    exact mul_nonneg (nn j) (by linarith)
  have max : (σ (secondIndicator p i.rep)).re≤1 := by
    rcases secondIndicator_simple p i.rep with hi|hi|hi <;> norm_num [hi]
  have bound : (∑ j,f j)≤D*(d i+1) := by
    simp only [f,mul_add,mul_one,Finset.sum_add_distrib,itot,isec]
    nlinarith only [mul_le_mul_of_nonneg_left max (Finset.sum_nonneg (fun j _ => sq_nonneg (d j)) : 0≤D)]
  have extra := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.subset_univ (insert t L))
    (fun j _ _ => nonnegative j)
  rw [Finset.sum_insert (Finset.mem_compl.mp htL)] at extra
  have cut : (∑ j∈L,f j)=2*W i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [f,lp hj,w,dim]
    ring
  have ft : f t=(M i t:ℝ)*D := by
    simp [f,w,ts,dt]
    ring
  rw [cut,ft] at extra
  rw [qi]
  linarith only [extra,bound]

end CatLib.FusionCenter
