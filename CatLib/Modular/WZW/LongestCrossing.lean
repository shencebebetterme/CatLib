/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:15:38 +08:00
-/
module

public import CatLib.Modular.WZW.LongestSwap
public import CatLib.Modular.WZW.TypeOne
public import CatLib.HopfAlgebra.Quantum.GradedIso
public import CatLib.HopfAlgebra.Quantum.WeylTransfer

/-! # The longest-word crossing for type-one representations

The only Weyl-group input here concerns the action on individual
generators. It need not assert any tensor identities. The root factors
give a natural family of graded representation isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)

/-- Opposition of simple nodes for the chosen reduced longest word. -/
def LongestAction : Prop :=
  ∀ i, ∃ j, Opposes (t.quantumDatum k) t.longestWord j i

namespace LongestAction
variable {t k} (h : t.LongestAction k)
  (X Y : t.TypeOneModules k)

include h in
theorem swap_dp (s : Half) (i : Fin t.rank) (n : ℕ) (v : (X ⊗ Y).obj.obj.V) :
    longestSwap X.property Y.property ((X ⊗ Y).obj.obj.ρ (dp (t.quantumDatum k) s i n) v) =
      (Y ⊗ X).obj.obj.ρ (dp (t.quantumDatum k) s i n) (longestSwap X.property Y.property v) := by
  obtain ⟨j,hj⟩ := h i
  exact longestSwap_dp X.property Y.property hj s n v

/-- The crossing is defined on the integral type-one category. -/
def crossing : X ⊗ Y ≅ Y ⊗ X :=
  (typeOne (t.quantumDatum k)).isoMk
    (WeightModule.gradedIso (X := (X ⊗ Y).obj) (Y := (Y ⊗ X).obj)
      (longestSwap X.property Y.property) (longestSwap_proj X.property Y.property)
      (h.swap_dp X Y))

theorem natural {X' Y' : t.TypeOneModules k} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (h.crossing X' Y').hom = (h.crossing X Y).hom ≫ (g ⊗ₘ f) := by
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact (longestSwap_natural X.property Y.property X'.property Y'.property f.hom g.hom v).symm

theorem highest (a : Weight t k) {b : Fin t.rank → ℤ} {x : X.obj.obj.V} {y : Y.obj.obj.V}
    (hx : GradedHighest a.val X.obj x) (hy : Y.obj.p.proj b y = y) :
    (h.crossing X Y).hom.hom.val.hom.hom (x ⊗ₜ[ℂ] y) =
      t.cartanPhase k a.degree b • (y ⊗ₜ[ℂ] x) :=
  longestSwap_highest X.property Y.property a hx hy

end LongestAction
end CatLib.WZW.DynkinType
