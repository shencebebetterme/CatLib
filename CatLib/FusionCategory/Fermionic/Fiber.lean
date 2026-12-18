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
The theorem starts with an extension and concerns Witt classes. -/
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

/-- The canonical map from the sixteen choices to realized Witt classes
is a bijection, without any choice of representatives in the codomain. -/
def Extends.equiv (x : Extends B X) : Fin 16 ≃
    {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, Extends B Y ∧ classOf Y = c} := by
  let f : Fin 16 → {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, Extends B Y ∧ classOf Y = c} :=
    fun i => ⟨classOf X + i.val • classOf Ising.model, x.rotate i.val⟩
  refine Equiv.ofBijective f ⟨fun i j h => distinct (add_left_cancel (congrArg Subtype.val h)), ?_⟩
  intro c
  obtain ⟨i,hi,_⟩ := (x.spectrum c.val).mp c.property
  exact ⟨i,Subtype.ext hi.symm⟩

theorem Extends.card (x : Extends B X) :
    Nat.card {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, Extends B Y ∧ classOf Y = c} = 16 :=
  (Nat.card_congr x.equiv.symm).trans (Nat.card_fin 16)

end CatLib.Fermionic
