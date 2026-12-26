/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:26:57 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Extension
public import CatLib.FusionCategory.SuperWitt.ExtensionExistence
public import CatLib.FusionCategory.Fermionic.Phases

/-! # The sixteen shifts of a minimal modular extension -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- Every minimal extension and every charge from the Ising cycle
give a minimal extension in their sum class. -/
theorem Extends.rotate (h : Extends B X) (n : ℕ) :
    ∃ U : Witt.Model ℂ, Extends B U ∧
      classOf U = classOf X + n • classOf Ising.model := by
  obtain ⟨Y,y,e⟩ := representatives n
  rw [← e]
  exact h.shift y.fermion y.dim

/-- The algebraic extension problem has a solution for every super-Witt model. -/
theorem exists_extension (B : SuperWitt.Model ℂ) : ∃ X, Extends B X := by
  obtain ⟨X,i,h,_⟩ := B.exists_minimalExtension
  exact ⟨X,i,h⟩

/-- Select sixteen representatives whenever the Ising shifts stay in a
given family. This also applies to closures with unitary structures. -/
theorem sixteen_of_rotate {P : Witt.Model ℂ → Prop} (x : WittGroup ℂ)
    (rotate : ∀ n : ℕ, ∃ U, P U ∧ classOf U = x + n • classOf Ising.model) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, P (U i)) ∧
      (∀ i, classOf (U i) = x + i.val • classOf Ising.model) ∧
      Function.Injective (fun i => classOf (U i)) := by
  choose U e d using fun i : Fin 16 => rotate i.val
  refine ⟨U,e,d,fun i j eq => distinct ?_⟩
  exact add_left_cancel ((d i).symm.trans (eq.trans (d j)))

/-- A single minimal extension gives sixteen pairwise Witt-inequivalent ones. -/
theorem Extends.sixteen (h : Extends B X) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, Extends B (U i)) ∧
      (∀ i, classOf (U i) = classOf X + i.val • classOf Ising.model) ∧
      Function.Injective (fun i => classOf (U i)) :=
  sixteen_of_rotate (classOf X) h.rotate

/-- Sixteen pairwise Witt-inequivalent minimal extensions of an arbitrary
slightly degenerate braided fusion category over ℂ. -/
theorem sixteen (B : SuperWitt.Model ℂ) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, Extends B (U i)) ∧
      Function.Injective (fun i => classOf (U i)) := by
  obtain ⟨X,h⟩ := exists_extension B
  obtain ⟨U,e,_,n⟩ := h.sixteen
  exact ⟨U,e,n⟩

/-- Charge multiplication holds for any positive representatives of the
three classes, independently of the choices in the condensation. -/
theorem shift_charge {a : ℂ} (y : FermionicFour Y a)
    (e : classOf Z = classOf X + classOf Y)
    [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Z.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Z.C}
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    multiplicativeCentralCharge s = multiplicativeCentralCharge r * a := by
  suffices ∀ V : Witt.Model ℂ, Witt.Product X Y V →
      multiplicativeCentralCharge s = multiplicativeCentralCharge r * a from
    this _ (X.tensorProduct Y)
  intro V p
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ V.C
  obtain ⟨u,hu,eu⟩ := y.ribbon
  obtain ⟨t,ht⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (p.pseudoUnitary (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩) y.pu)
  rw [charge_eq_of_class_eq (e.trans p.add) hs ht, p.charge_mul hr hu ht, eu]

end CatLib.Fermionic
