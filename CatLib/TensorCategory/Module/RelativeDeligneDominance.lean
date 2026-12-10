module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Dominance of the relative Deligne product

For `P = M ⊠_C N`, restriction to the pure tensors detects transformations
of right-exact linear functors. Testing with `Hom(X,-)` shows that the pure
tensors coseparate morphisms of projectives. In a semisimple target every
simple object is therefore a direct summand of a single pure tensor.

See Douglas, Schommer-Pries and Snyder, *The balanced tensor product of
module categories*, §3 on the universal property of balanced products.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
attribute [local instance] Abelian.hasFiniteBiproducts
namespace CatLib
set_option backward.isDefEq.respectTransparency false
universe u v vT uT

/-- For a projective object `X` the linear functor `Hom(X,-)` preserves
finite colimits. Exactness and surjectivity follow by projective lifting. -/
theorem linearCoyoneda_preservesFiniteColimits_of_projective (k : Type*) [Field k]
    {P : Type*} [Category* P] [Abelian P] [Linear k P] (X : P) [Projective X] :
    PreservesFiniteColimits ((linearCoyoneda k P).obj (op X)) := by
  let F := (linearCoyoneda k P).obj (op X)
  apply ((Functor.preservesFiniteColimits_tfae F).out 1 4).mp
  intro S hs
  let := hs.epi_g
  constructor
  · apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).2
    intro a z
    exact ⟨hs.exact.liftFromProjective a z, hs.exact.liftFromProjective_comp _ _⟩
  · apply (ModuleCat.epi_iff_surjective _).2
    intro a
    exact ⟨Projective.factorThru a S.g, Projective.factorThru_comp _ _⟩

namespace RelativeDeligneTensorProduct
variable {k : Type u} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N]

section
variable {P : Type*} [Category* P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{vT,uT} (C := C) (M := M) (N := N) (P := P) k)
    {E : Type uT} [Category.{vT} E] [Abelian E] [Linear k E]

/-- Natural transformations between right-exact linear functors out of
`M ⊠_C N` agree if they agree at all pure tensors `T(m,n)`. -/
theorem natTrans_ext {F G : P ⥤ E} [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    [F.Linear k] [G.Linear k] {α β : F ⟶ G}
    (h : ∀ m n, α.app (T.tensor.obj.toFunctor.obj (m,n)) =
      β.app (T.tensor.obj.toFunctor.obj (m,n))) : α = β := by
  let R := relativeDeligneRestriction E k T.tensor
  let := T.universal E
  let F' : RightExactLinearFunctor k P E :=
    ⟨F, inferInstanceAs (PreservesFiniteColimits F), inferInstance⟩
  let G' : RightExactLinearFunctor k P E :=
    ⟨G, inferInstanceAs (PreservesFiniteColimits G), inferInstance⟩
  suffices (ObjectProperty.homMk α : F' ⟶ G') = ObjectProperty.homMk β from
    congrArg (fun g : F' ⟶ G' => g.hom) this
  apply R.map_injective
  apply ObjectProperty.hom_ext
  apply BalancedBifunctor.Hom.ext
  exact NatTrans.ext (funext fun p => h p.1 p.2)

end

section
variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max (v+1) u}
      (C := C) (M := M) (N := N) (P := P) k)

/-- Maps between projectives are determined by postcomposition with all
maps to pure tensors. The test uses the linear co-Yoneda embedding. -/
theorem hom_ext_projective {X Y : P} [Projective X] [Projective Y] {f g : X ⟶ Y}
    (h : ∀ (m : M) (n : N) (p : Y ⟶ T.tensor.obj.toFunctor.obj (m,n)), f ≫ p = g ≫ p) :
    f = g := by
  let := linearCoyoneda_preservesFiniteColimits_of_projective k X
  let := linearCoyoneda_preservesFiniteColimits_of_projective k Y
  apply Quiver.Hom.op_inj
  apply (linearCoyoneda k P).map_injective
  apply T.natTrans_ext
  intro m n
  apply ModuleCat.hom_ext
  exact LinearMap.ext (h m n)

/-- Every nonzero projective admits a nonzero map to a pure tensor. -/
theorem exists_nonzero_to_tensor (X : P) [Projective X] (nz : 𝟙 X ≠ 0) :
    ∃ (m : M) (n : N) (f : X ⟶ T.tensor.obj.toFunctor.obj (m,n)), f ≠ 0 := by
  by_contra! h
  exact nz (T.hom_ext_projective fun m n p => by rw [Category.id_comp, zero_comp, h m n p])

/-- A simple projective-injective object is a retract of one pure tensor,
even when the rest of the target is not semisimple. -/
theorem exists_retract_simple_of_projective_injective (X : P) [Simple X] [Projective X]
    [Injective X] : ∃ m n, Nonempty (Retract X (T.tensor.obj.toFunctor.obj (m,n))) := by
  obtain ⟨m,n,f,nz⟩ := T.exists_nonzero_to_tensor X (id_nonzero X)
  let := mono_of_nonzero_from_simple nz
  exact ⟨m,n,⟨⟨f, Injective.factorThru (𝟙 _) f, Injective.comp_factorThru ..⟩⟩⟩

/-- In a semisimple relative Deligne product every simple is a direct
summand of a single exterior tensor `T(m,n)`. -/
theorem exists_retract_simple_of_semisimple (ss : ∀ Y : P, IsFiniteSemisimple Y)
    (X : P) [Simple X] :
    ∃ m n, Nonempty (Retract X (T.tensor.obj.toFunctor.obj (m,n))) := by
  let (Y : P) := projective_of_semisimple ss Y
  obtain ⟨m,n,f,nz⟩ := T.exists_nonzero_to_tensor X (id_nonzero X)
  have mf : Mono f := mono_of_nonzero_from_simple nz
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    mf (inferInstanceAs (Epi (cokernel.π f)))
  exact ⟨m,n,⟨⟨f, hs.splittingOfProjective.r, hs.splittingOfProjective.f_r⟩⟩⟩

end

/-- For a multifusion target the balanced product is dominant, over any
field. The factors need no finiteness or semisimplicity assumptions. -/
theorem exists_retract_simple {P : Type*} [Category.{v} P] [MultifusionCategory k P]
    (T : RelativeDeligneTensorProduct.{v,max (v+1) u} (C := C) (M := M) (N := N) (P := P) k)
    (X : P) [Simple X] :
    ∃ m n, Nonempty (Retract X (T.tensor.obj.toFunctor.obj (m,n))) :=
  T.exists_retract_simple_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X

end RelativeDeligneTensorProduct
end CatLib
