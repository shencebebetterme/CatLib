/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:59:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectivePentagon
public import CatLib.FusionCategory.Frobenius.DeletionValues

/-! # Projective factorization on the ordered cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}

abbrev P := stabilizer (id : Fin 3 → Fin 3)

def restrictPure (w : Fin 4 → I) (j : Sheet) : Pure w →* P where
  toFun g := ⟨cut g.val.val j,pure_le_stabilizer _ (cut_pure g.property j)⟩
  map_one' := Subtype.ext (cut_one j)
  map_mul' g h := Subtype.ext (by
    change cut (g.val.val * h.val.val) j = cut g.val.val j * cut h.val.val j
    rw [cut_mul,act_pure (g := h.val.val) h.property])

theorem pair (X Y : G) :
    ∃ f : P →* G, (∀ g : P, g.val = Three.b^2 → f g = X) ∧
      (∀ g : P, g.val = Three.a^2 → f g = Y) ∧
      (∀ g : P, g.val = fullTwist 3 → f g = 1) := by
  obtain ⟨p,x,y,z,_⟩ := Three.comparison (id : Fin 3 → Fin 3) Function.injective_id 0
  obtain ⟨F,h,k⟩ := (Four.triangle_iff 0 Y X).mpr ⟨pow_zero _,pow_zero _,pow_zero _⟩
  refine ⟨F.comp p,?_,?_,?_⟩
  · intro g e
    have t : g = adjacentTwist id 0 := by
      apply Subtype.ext
      change g.val = twist (strand 3) 0 2
      rw [e,twist_two]; rfl
    rw [t,MonoidHom.comp_apply,y,k]
  · intro g e
    have t : g = adjacentTwist id 1 := by
      apply Subtype.ext
      change g.val = twist (strand 3) 1 2
      rw [e,twist_two]; rfl
    rw [t,MonoidHom.comp_apply,x,h]
  intro g e
  rw [show g = Three.total id from Subtype.ext e,MonoidHom.comp_apply,z,map_one]

def atLoop (w : Fin 4 → I) (i j : ℕ) (a : i ≤ j) (b : j ≤ 4) : Pure w :=
  ⟨Hexagon.loop w i j,(show DiskTwist (Hexagon.loop w i j).val from
    intervalGenerators_twist w (loop_mem a b)).pure⟩

local notation "L" => atLoop w

theorem match_five (r : Pure w →* G)
    (s : Shapes (r (L 0 2 (by decide) (by decide))) (r (L 1 3 (by decide) (by decide)))
      (r (L 2 4 (by decide) le_rfl)) (r (L 0 3 (by decide) (by decide)))
      (r (L 1 4 (by decide) le_rfl))) :
    ∃ (j : Sheet) (f : P →* G), (∀ g : P, g.val = fullTwist 3 → f g = 1) ∧
      ∀ (i k : ℕ) (a : i+2 ≤ k) (b : k ≤ 4), k-i < 4 →
        r (L i k (by omega) b) = f (restrictPure w j (L i k (by omega) b)) := by
  let A := L 0 2 (by decide) (by decide)
  let B := L 1 3 (by decide) (by decide)
  let C := L 2 4 (by decide) le_rfl
  let D := L 0 3 (by decide) (by decide)
  let E := L 1 4 (by decide) le_rfl
  suffices ∃ (j : Sheet) (f : P →* G), (∀ g : P, g.val = fullTwist 3 → f g = 1) ∧
      r A = f (restrictPure w j A) ∧ r B = f (restrictPure w j B) ∧
      r C = f (restrictPure w j C) ∧ r D = f (restrictPure w j D) ∧
      r E = f (restrictPure w j E) by
    obtain ⟨j,f,z,a,b,c,d,e⟩ := this
    refine ⟨j,f,z,fun i k h hi t => ?_⟩
    rcases (by omega : (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 3) ∨ (i = 2 ∧ k = 4) ∨
      (i = 0 ∧ k = 3) ∨ (i = 1 ∧ k = 4)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    · exact b
    · exact c
    · exact d
    exact e
  have hA (j : Sheet) : (restrictPure w j A).val = table (Three.b^2) ![1,1,Three.b^2,Three.b^2] j := by
    change cut (Hexagon.loop w 0 2).val j = _
    rw [loop_val (by decide) (by decide)]
    exact cut_A j
  have hB (j : Sheet) : (restrictPure w j B).val = table (Three.a^2) ![Three.b^2,1,1,Three.a^2] j := by
    change cut (Hexagon.loop w 1 3).val j = _
    rw [loop_val (by decide) (by decide)]
    exact cut_B j
  have hC (j : Sheet) : (restrictPure w j C).val = table (Three.b^2) ![Three.a^2,Three.a^2,1,1] j := by
    change cut (Hexagon.loop w 2 4).val j = _
    rw [loop_val (by decide) (by decide)]
    exact cut_C j
  have hD (j : Sheet) : (restrictPure w j D).val = table (fullTwist 3) ![Three.b^2,Three.b^2,Three.b^2,fullTwist 3] j := by
    change cut (Hexagon.loop w 0 3).val j = _
    rw [loop_val (by decide) (by decide)]
    exact cut_D j
  have hE (j : Sheet) : (restrictPure w j E).val = table (fullTwist 3) ![fullTwist 3,Three.a^2,Three.a^2,Three.a^2] j := by
    change cut (Hexagon.loop w 1 4).val j = _
    rw [loop_val (by decide) (by decide)]
    exact cut_E j
  have one (f : P →* G) (g : P) (e : g.val = 1) : f g = 1 := by
    rw [show g = 1 from Subtype.ext e,map_one]
  change Shapes (r A) (r B) (r C) (r D) (r E) at s
  rcases s with ⟨a,e,d⟩|⟨a,b,c⟩|⟨b,c,d⟩|⟨c,d,e⟩|⟨d,e,a⟩
  · obtain ⟨f,x,y,z⟩ := pair (r B) (r C)
    refine ⟨some 0,f,z,a.trans (one f _ (hA _)).symm,
      (x _ (hB _)).symm,
      (y _ (hC _)).symm,
      d.trans (x _ (hD _)).symm,
      e.trans (z _ (hE _)).symm⟩
  · obtain ⟨f,x,y,z⟩ := pair (r D) (r C)
    refine ⟨some 1,f,z,a.trans (one f _ (hA _)).symm,
      b.trans (one f _ (hB _)).symm,
      (y _ (hC _)).symm,
      (x _ (hD _)).symm,
      c.symm.trans (y _ (hE _)).symm⟩
  · obtain ⟨f,x,y,z⟩ := pair (r A) (r E)
    refine ⟨some 2,f,z,(x _ (hA _)).symm,
      b.trans (one f _ (hB _)).symm,
      c.trans (one f _ (hC _)).symm,
      d.trans (x _ (hD _)).symm,
      (y _ (hE _)).symm⟩
  · obtain ⟨f,x,y,z⟩ := pair (r A) (r B)
    refine ⟨some 3,f,z,(x _ (hA _)).symm,
      (y _ (hB _)).symm,
      c.trans (one f _ (hC _)).symm,
      d.trans (z _ (hD _)).symm,
      e.trans (y _ (hE _)).symm⟩
  · obtain ⟨f,x,y,z⟩ := pair (r A) (r B)
    refine ⟨none,f,z,(x _ (hA _)).symm,
      (y _ (hB _)).symm,
      a.symm.trans (x _ (hC _)).symm,
      d.trans (z _ (hD _)).symm,
      e.trans (z _ (hE _)).symm⟩

variable [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
local notation "M" => End ℂ V

omit [FiniteDimensional ℂ V] in
theorem trivial_of_scalar {g : stabilizer w} (c : Scalar (ρ g)) : adjoint ρ g = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro X
  change ρ g * (X * ρ g⁻¹) = X
  obtain ⟨t,ht⟩ := c
  have e : Commute (ρ g) X := ht.symm ▸ (Commute.one_left X).smul_left t
  rw [← mul_assoc,e.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem factor (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (sc : ProperScalar ρ) :
    ∃ (j : Sheet) (f : P →* (End ℂ M)ˣ), f (Three.total id) = 1 ∧
      ∀ x : Pure w, adjoint ρ x.val = f (restrictPure w j x) := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  let r := (ρ.linHom ρ).toHomUnits.comp (Pure w).subtype
  obtain ⟨j,f,z,h⟩ := match_five r (shapes ρ irr q dim sc)
  let u := f.comp (restrictPure w j)
  refine ⟨j,f,z _ rfl,fun x => ?_⟩
  suffices Pure w ≤ (r.eqLocus u).map (Pure w).subtype by
    obtain ⟨y,hy,e⟩ := this x.property
    have : y = x := Subtype.ext e
    subst y
    exact hy
  apply (intervalGenerators_kernel w).le.trans
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have px : x ∈ Pure w := (show DiskTwist x.val from intervalGenerators_twist w hx).pure
  refine ⟨⟨x,px⟩,?_,rfl⟩
  change r ⟨x,px⟩ = f (restrictPure w j ⟨x,px⟩)
  obtain ⟨i,l,hi,e⟩ := hx
  by_cases small : l ≤ 1
  · have a : (⟨x,px⟩ : Pure w) = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change x.val = 1
      rw [← e]
      interval_cases l
      · rfl
      rw [twist_one]
    rw [a,map_one,map_one,map_one]
  by_cases all : l = 4
  · have c : Scalar (ρ x) := by
      apply scalar_of_interval_central ρ irr q
      rintro y ⟨k,m,le,t⟩
      apply Commute.map
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,← e,← t]
      exact (nested (strand_artin 4) _ _ _ _ hi (by omega) (by omega)).symm.eq
    have z' : r ⟨x,px⟩ = 1 := trivial_of_scalar ρ c
    rw [z']
    symm
    have a : (restrictPure w j ⟨x,px⟩).val = table (fullTwist 3 ^ 2)
        ![fullTwist 3,fullTwist 3,fullTwist 3,fullTwist 3] j := by
      change cut x.val j = _
      rw [← e,all,show i = 0 by omega,full_interval,cut_full]
    cases j with
    | none =>
      rw [show restrictPure w none ⟨x,px⟩ = Three.total id ^ 2 from Subtype.ext a,
        map_pow,z _ rfl,one_pow]
    | some k => fin_cases k <;> exact z _ a
  have a : (⟨x,px⟩ : Pure w) = L i (i+l) (by omega) hi := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val = (Hexagon.loop w i (i+l)).val
    rw [loop_val (by omega) hi,Nat.add_sub_cancel_left,e]
  rw [a]
  exact h i (i+l) (by omega) hi (by omega)

end CatLib.Frobenius.External.Forget
