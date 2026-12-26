/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:34:19 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.ChargeBound

/-! # The sixteen Witt classes of minimal extensions -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- Every dimension-four nondegenerate braided fusion category containing
a fermion belongs to the Ising cycle. -/
theorem four_class (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) (h : X.HasFermion) :
    ∃ n : Fin 16, classOf X = n.val • classOf Ising.model := by
  let := SimpleClass.fintype ℂ X.C
  have pu : IsPseudoUnitary X.C := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ⟨4, by norm_num; exact dim⟩
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  obtain ⟨n,hn,e⟩ := Ising.ζ_primitive.eq_pow_of_pow_eq_one (charge_bound (X := X) hr dim h)
  obtain ⟨Y,y,d⟩ := representatives n
  exact ⟨⟨n,hn⟩, ((FermionicFour.of_ribbon (X := X) h dim hr e.symm).class_eq y).trans d⟩

/-- Witt classes of actual minimal extensions form one full coset.
The chosen origin specifies the coordinates in the coset. -/
theorem Extends.spectrum (x : Extends B X) (c : WittGroup ℂ) :
    (∃ Y : Witt.Model ℂ, Extends B Y ∧ classOf Y = c) ↔
      ∃! i : Fin 16, c = classOf X + i.val • classOf Ising.model := by
  constructor
  · rintro ⟨Y,y,rfl⟩
    obtain ⟨W,f,d,e⟩ := y.difference x
    obtain ⟨i,hi⟩ := four_class d f
    have eq : classOf Y = classOf X + i.val • classOf Ising.model := by
      rw [← hi, e]; abel
    exact ⟨i,eq,fun j hj => distinct (add_left_cancel (hj.symm.trans eq))⟩
  · rintro ⟨i,rfl,_⟩
    exact x.rotate i.val

/-- Coordinates for any family with the prescribed realized spectrum. -/
def equivOfSpectrum {P : Witt.Model ℂ → Prop} (x : WittGroup ℂ)
    (spectrum : ∀ c : WittGroup ℂ, (∃ Y, P Y ∧ classOf Y = c) ↔
      ∃! i : Fin 16, c = x + i.val • classOf Ising.model) :
    Fin 16 ≃ {c : WittGroup ℂ // ∃ Y, P Y ∧ classOf Y = c} := by
  let f (i : Fin 16) := x + i.val • classOf Ising.model
  have unique (i : Fin 16) : ∃! j : Fin 16, f i = x + j.val • classOf Ising.model :=
    ⟨i,rfl,fun j h => distinct (add_left_cancel h.symm)⟩
  refine Equiv.ofBijective (fun i => ⟨f i,(spectrum _).mpr (unique i)⟩)
    ⟨fun _ _ h => distinct (add_left_cancel (congrArg Subtype.val h)),?_⟩
  intro c
  obtain ⟨i,h,_⟩ := (spectrum c.val).mp c.property
  exact ⟨i,Subtype.ext h.symm⟩

/-- Witt classes of targets of actual minimal extensions of the fixed base. -/
abbrev Realized (B : SuperWitt.Model ℂ) :=
  {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, Extends B Y ∧ classOf Y = c}

/-- A coordinate chart with the given origin. -/
def Extends.equiv (x : Extends B X) : Fin 16 ≃ Realized B :=
  equivOfSpectrum (classOf X) x.spectrum

theorem Extends.card (x : Extends B X) : Nat.card (Realized B) = 16 :=
  (Nat.card_congr x.equiv.symm).trans (Nat.card_fin 16)

/-- Choose the origin supplied by existence of minimal extensions. -/
def realizedEquiv (B : SuperWitt.Model ℂ) : Fin 16 ≃ Realized B :=
  (exists_extension B).choose_spec.equiv

theorem card_realized (B : SuperWitt.Model ℂ) : Nat.card (Realized B) = 16 :=
  (Nat.card_congr (realizedEquiv B).symm).trans (Nat.card_fin 16)

end CatLib.Fermionic
