/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:20:02 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.OverTarget
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse

/-! # Recognition of a Hopf monad as the orbit monad of a tensor action -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory Limits MonoidalCategory TensorFunctor Functor.OplaxMonoidal Cross
open scoped FiniteFunctions
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u

section
variable {C : Type*} [Category* C] [MonoidalCategory C] (T : Monad C) [IsBimonad T]

/-- Reconstructing the free adjoint's oplax structure from the forgetful
functor recovers the specified tensor comparison of T. -/
theorem canonical_delta (X Y : C) :
    letI := T.adj.leftAdjointOplaxMonoidal
    δ T.adj.toMonad.toFunctor X Y = δ T.toFunctor X Y := by
  have eq := T.adj.unit_app_tensor_comp_map_δ X Y
  let f := δ T.free X Y
  have e : (T.adj.homEquiv _ _).symm
      ((T.adj.unit.app X ⊗ₘ T.adj.unit.app Y) ≫ Functor.LaxMonoidal.μ T.forget _ _) = f :=
    (T.adj.homEquiv _ _).symm_apply_eq.mpr eq.symm
  let := T.adj.leftAdjointOplaxMonoidal
  change T.forget.map ((T.adj.homEquiv _ _).symm _) ≫ 𝟙 _ = _
  erw [e,Category.comp_id]
  rfl

theorem canonical_cocommutative (c : Cocommutative T) :
    letI := T.adj.leftAdjointOplaxMonoidal
    Cocommutative T.adj.toMonad := by
  let := T.adj.leftAdjointOplaxMonoidal
  intro x V
  erw [canonical_delta,canonical_delta]
  exact c x V

end

variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [TensorCategory k C]
    (T : Monad C) [IsBimonad T] [T.toFunctor.Additive] [T.toFunctor.Linear k]
    [PreservesFiniteColimits T.toFunctor] [T.toFunctor.Faithful]

/-- The induced coend of a faithful normal Hopf monad. -/
abbrev coend (h : Hopf T) (n : Normal T) : BijectiveHopfAlgebra k := by
  let := ((hopf_iff T).mp h).some
  let := algebraCategory k T
  let := forgetTensor k T
  let s := (exact_iff k T).mpr ⟨n,inferInstance⟩
  exact kernelHopf k T.adj s.normal s.dominant

/-- Theorem 4.24. A single action on the original category realizes both
the induced Hopf algebra and the given monad, including the two oplax maps. -/
theorem orbit_recognition (h : Hopf T) (n : Normal T) (c : Cocommutative T)
    (s : IsSplitSemisimpleAlgebra k (coend k T h n).val) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (_ : CategoricalGroupAction G C) (_ : TensorGroupAction k G C),
      Nonempty ((coend k T h n).val ≃ₐc[k] (G → k)) ∧
      letI := (EquivariantObject.inductionAdjunction G C).leftAdjointOplaxMonoidal
      ∃ e : (EquivariantObject.inductionAdjunction G C).toMonad ≅ T, IsBimonadHom e.hom := by
  let := ((hopf_iff T).mp h).some
  let := algebraCategory k T
  let := forgetTensor k T
  let z := (exact_iff k T).mpr ⟨n,inferInstance⟩
  obtain ⟨G,gr,t,w⟩ := of_split_semisimple k T.adj z.normal z.dominant s
    (canonical_cocommutative T c)
  obtain ⟨act,tens,J,mJ,eJ,lJ,p,hp⟩ := w.over_target k
  let b := EquivariantObject.inductionAdjunction G C
  let := b.leftAdjointOplaxMonoidal
  let e := asIso (monadMap T.adj b J p)
  exact ⟨G,gr,t,act,tens,w.coordinates k T.adj z.normal z.dominant,
    e ≪≫ Adjunction.adjToMonadIso T,(bimonadMap T.adj b J p).comp (roundTrip T)⟩

end CatLib.Bimonad
