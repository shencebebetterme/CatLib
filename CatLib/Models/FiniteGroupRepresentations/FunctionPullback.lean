/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:54:19 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.FunctionAlgebra
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Pullbacks of functions on finite G-sets

An algebra map between two finite function algebras is pullback along a unique
map of sets. Equivariance is reflected by the same construction. -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.FiniteAction
open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] {G X Y : Type u} [Group G] [Finite X] [Finite Y]
  [MulAction G X] [MulAction G Y]

/-- Precomposition as a morphism of internal algebras. -/
def pullback (f : Y →[G] X) : algebra k G X ⟶ algebra k G Y := by
  let L : (X → k) →ₗ[k] (Y → k) :=
    { toFun := fun a y => a (f y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : (algebra k G X).X ⟶ (algebra k G Y).X :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom L)
      comm := fun g => by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        funext y
        exact congrArg (a : X → k) (f.map_smul g⁻¹ y).symm }
  refine Mon.Hom.mk' P ?_ ?_
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    rfl

@[simp] theorem pullback_apply (f : Y →[G] X) (a : X → k) (y : Y) :
    (pullback k f).hom.hom.hom.hom a y = a (f y) := rfl

omit [Finite X] in
private theorem eval_ext {x y : X} (h : ∀ f : X → k, f x = f y) : x = y := by
  classical
  by_contra n
  simpa [n] using h (fun z => if x = z then 1 else 0)

private theorem eval_point (F : algebra k G X ⟶ algebra k G Y) (y : Y) :
    ∃ x : X, ∀ a : X → k, F.hom.hom.hom.hom a y = a x := by
  let L : (X → k) →ₗ[k] k := (LinearMap.proj y).comp F.hom.hom.hom.hom
  have one : L 1 = 1 :=
    congrArg (fun t => t.hom.hom.hom (1 : k) y) (IsMonHom.one_hom F.hom)
  have mul (a b : X → k) : L (a * b) = L a * L b :=
    congrArg (fun t => t.hom.hom.hom (a ⊗ₜ[k] b) y) (IsMonHom.mul_hom F.hom)
  obtain ⟨x,h⟩ := (AlgHom.ofLinearMap L one mul).eq_piEvalAlgHom
  exact ⟨x,fun a => DFunLike.congr_fun h a⟩

theorem pullback_bijective :
    Function.Bijective (pullback k (G := G) (X := X) (Y := Y)) := by
  constructor
  · intro f g h
    ext y
    apply eval_ext k
    intro a
    exact congrArg (fun F => F.hom.hom.hom.hom a y) h
  · intro F
    choose f val using eval_point k F
    have equivariant (g : G) (y : Y) : f (g • y) = g • f y := by
      apply eval_ext k
      intro a
      have comm := congrArg (fun t => t.hom.hom a y) (F.hom.comm g⁻¹)
      change F.hom.hom.hom.hom (permutation k G X g⁻¹ a) y =
        F.hom.hom.hom.hom a (g⁻¹⁻¹ • y) at comm
      rw [val, val, permutation_apply, inv_inv] at comm
      exact comm.symm
    refine ⟨⟨f,equivariant⟩,?_⟩
    apply Mon.Hom.ext
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext y
    exact (val y a).symm

/-- The contravariant correspondence on maps of finite G-sets. -/
def pullbackEquiv : (Y →[G] X) ≃ (algebra k G X ⟶ algebra k G Y) :=
  Equiv.ofBijective (pullback k) (pullback_bijective k)

omit [Finite X] in
/-- A map out of a homogeneous space exists exactly when the stabilizer of
some target point contains the defining subgroup. -/
theorem coset_map_iff (K : Subgroup G) :
    Nonempty ((G ⧸ K) →[G] X) ↔ ∃ x : X, K ≤ MulAction.stabilizer G x := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (1 : G), ?_⟩
    intro g hg
    have fixed : g • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
      MulAction.mem_stabilizer_iff.mp (by rwa [MulAction.stabilizer_quotient])
    rw [MulAction.mem_stabilizer_iff, ← f.map_smul, fixed]
  · rintro ⟨x,h⟩
    refine ⟨⟨fun z => MulAction.ofQuotientStabilizer G x
      (Subgroup.quotientMapOfLE h z),?_⟩⟩
    intro g z
    induction z using QuotientGroup.induction_on with
    | _ a => exact MulAction.ofQuotientStabilizer_smul G x g (a : G ⧸ _)

/-- Equivariant maps from `G/K` to `G/H` correspond to cosets whose
conjugate of `H` contains `K`. -/
theorem map_between_cosets (K H : Subgroup G) :
    Nonempty ((G ⧸ K) →[G] G ⧸ H) ↔ ∃ g : ConjAct G, K ≤ g • H := by
  rw [coset_map_iff]
  have stabilizer (g : G) :
      MulAction.stabilizer G (g • ((1 : G) : G ⧸ H)) = ConjAct.toConjAct g • H := by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
    rfl
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G ((1 : G) : G ⧸ H) x
    exact ⟨ConjAct.toConjAct g, h.trans_eq (stabilizer g)⟩
  · rintro ⟨g,h⟩
    exact ⟨g.ofConjAct • ((1 : G) : G ⧸ H), h.trans_eq (stabilizer g.ofConjAct).symm⟩

end CatLib.FiniteGroupRepresentations.FiniteAction
