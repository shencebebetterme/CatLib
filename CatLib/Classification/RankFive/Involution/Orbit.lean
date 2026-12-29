/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:37:13 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Conjugates
public import CatLib.FusionCategory.Dimension.CodegreeDNumber
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.NumberTheory.FixedIntegers

/-!
# The rational positive row

The dimension character and its conjugate account for two of the three
rows on which the involution acts by one. The third row is fixed under
every rational automorphism of the complex numbers. Compare S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

/-- A pair of conjugate Perron rows and the remaining positive row. -/
structure Orbit (o : InvolutionOrbit C) where
  σ : G
  move : σ D ≠ D
  χ : R
  pos : o.Positive χ
  ne : χ ≠ (d)
  ne' : χ ≠ twist σ (d)
  all : ∀ ψ, o.Positive ψ → ψ = (d) ∨ ψ = twist σ (d) ∨ ψ = χ
  pair : ∀ τ : G, twist τ (d) = (d) ∨ twist τ (d) = twist σ (d)

private theorem perron_ne {σ : G} (move : σ D ≠ D) : twist σ (d) ≠ (d) := by
  intro h
  have q := congrArg dualCodegree h
  rw [twist,dualCodegree_comp,fp_codegree] at q
  exact move q

omit [Fintype (SimpleClass C)] in
private theorem perron_automorphism (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ σ : G, σ D ≠ D := by
  by_contra! h
  have int : IsIntegral ℤ D :=
    (isIntegral_algebraMap_iff («R» := ℤ) (A := ℝ)).mpr (fusionGlobalFPDim_isIntegral ℂ)
  obtain ⟨z,hz⟩ := integer_of_fixed_complex int h
  exact irr ⟨z,by exact_mod_cast hz.symm⟩

include o in
/-- Since the action on positive rows contains no three-cycle, the
Perron orbit cannot have a third member. -/
private theorem no_third {σ : G} (move : σ D ≠ D)
    (sq : ∀ τ : G, twist τ (twist τ (d)) = (d)) (τ : G) :
    twist τ (d) = (d) ∨ twist τ (d) = twist σ (d) := by
  by_contra! bad
  have a := perron_ne move
  have b : twist σ (twist τ (d)) ≠ (d) := fun eq =>
    bad.2 (twist_inj σ (eq.trans (sq σ).symm))
  have c := (twist_inj σ).ne bad.1
  have e : twist σ (twist τ (d)) ≠ twist τ (d) := by
    intro eq
    have t : twist σ (twist τ (twist σ (twist τ (d)))) = (d) := sq (σ * τ)
    rw [eq,sq] at t
    exact a t
  let v : Fin 4 → R := ![(d),twist σ (d),twist τ (d),twist σ (twist τ (d))]
  have inj : Function.Injective v := by
    intro i j q
    fin_cases i <;> fin_cases j <;> simp [v] at q ⊢ <;> grind only
  have pos : ∀ i, o.Positive (v i) := by
    intro i
    fin_cases i <;> simp [v,o.positive_twist,o.positive_perron]
  have rank := (o.positive_independent v inj pos).fintype_card_le_finrank
  norm_num at rank

/-- The hypotheses are the ordinary character count and the existence
of each codegree quotient as a categorical dimension. -/
theorem orbit [Fintype (GrothendieckRing C →+* ℂ)] (full : Fintype.card R = 5)
    (obj : ∀ χ : R, ∃ X : C, (fusionFPDim ℂ X : ℂ) = D / dualCodegree χ)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) : Nonempty (Orbit o) := by
  obtain ⟨σ,hσ⟩ := perron_automorphism irr
  let s := Finset.univ.filter o.Positive
  have size : s.card = 3 := by
    simpa only [s,Fintype.card_subtype] using (o.sector_sizes full).1
  have small : ({(d),twist σ (d)} : Finset R).card < s.card :=
    Finset.card_le_two.trans_lt (by omega)
  obtain ⟨χ,h,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp at ne
  have eq : ({(d),twist σ (d),χ} : Finset R) = s := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,o.positive_perron⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(o.positive_twist _ _).mpr o.positive_perron⟩,h⟩
    · rw [Finset.card_insert_of_notMem,Finset.card_pair (Ne.symm ne.2)]
      · omega
      simp [Ne.symm ne.1,(perron_ne hσ).symm]
  refine ⟨⟨σ,hσ,χ,(Finset.mem_filter.mp h).2,ne.1,ne.2,?_,
    o.no_third hσ (o.perron_square full obj)⟩⟩
  intro ψ hp
  have mem : ψ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  rw [← eq] at mem
  simpa using mem

namespace Orbit
variable {o : InvolutionOrbit C} (q : Orbit o)

theorem second : twist q.σ (d) ≠ (d) := perron_ne q.move

include q in
theorem orbit_card : Nat.card (Set.range fun σ : G => twist σ (d)) = 2 := by
  have eq : Set.range (fun σ : G => twist σ (d)) = {(d),twist q.σ (d)} := by
    ext ψ
    constructor
    · rintro ⟨σ,rfl⟩
      simpa using q.pair σ
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨q.σ,rfl⟩
  rw [Nat.card_coe_set_eq,eq,Set.ncard_pair q.second.symm]

omit [Fintype (SimpleClass C)] in
theorem complementary (τ : G) : q.χ ≠ twist τ (d) := by
  rcases q.pair τ with e|e
  · exact q.ne.trans_eq e.symm
  · exact q.ne'.trans_eq e.symm

omit [Fintype (SimpleClass C)] in
theorem fixed (τ : G) : twist τ q.χ = q.χ := by
  rcases q.all _ ((o.positive_twist τ _).mpr q.pos) with e|e|e
  · exact (q.complementary τ.symm <| twist_inj τ <| e.trans
      (RingHom.ext (fun z => (τ.apply_symm_apply ((d) z)).symm))).elim
  · exact (q.complementary (τ.symm * q.σ) <| twist_inj τ <| e.trans
      (RingHom.ext (fun z => (τ.apply_symm_apply (q.σ ((d) z))).symm))).elim
  · exact e

theorem entry_int (i : Fin 5) : ∃ n : ℤ, (n : ℂ) = o.entry q.χ i :=
  integer_of_fixed_complex (grothendieck_character_isIntegral q.χ _) fun τ =>
    DFunLike.congr_fun (q.fixed τ) _

/-- Value of the rational row on the moving objects. -/
def u : ℤ := (q.entry_int 3).choose

/-- Value of the rational row on the fixed object. -/
def v : ℤ := (q.entry_int 2).choose

theorem entry_u : o.entry q.χ 3 = q.u := (q.entry_int 3).choose_spec.symm

theorem entry_v : o.entry q.χ 2 = q.v := (q.entry_int 2).choose_spec.symm

/-- The rational row's formal codegree. -/
def f : ℕ := 2 + 2 * q.u.natAbs ^ 2 + q.v.natAbs ^ 2

theorem f_cast {K : Type*} [CommRing K] :
    (q.f : K) = 2 + 2 * (q.u : K)^2 + (q.v : K)^2 := by
  suffices (q.f : ℤ) = 2 + 2 * q.u ^ 2 + q.v ^ 2 by
    have e := congrArg (Int.castRingHom K) this
    simpa using e
  simp [f]

theorem f_pos : 0 < q.f := by unfold f; omega

theorem codegree : dualCodegree q.χ = q.f := by
  rw [o.positive_codegree q.pos,q.entry_u,q.entry_v,q.f_cast]

theorem products : o.parameters.Products q.u q.v := by
  have h := o.positive_products q.pos
  rw [q.entry_u,q.entry_v] at h
  exact ⟨by exact_mod_cast h.xx,by exact_mod_cast h.xz,by exact_mod_cast h.zz⟩

end Orbit

end CatLib.RankFive.InvolutionOrbit
