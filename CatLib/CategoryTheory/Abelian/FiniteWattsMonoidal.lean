/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:47:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsTensor
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Finite bimodules and right exact endofunctors (EGNO 2.5.4)

Give bimodules the tensor product obtained by evaluating composition at A.
The balanced universal property below identifies this product with M ⊗[A] N,
with the outer left action from M and the outer right action from N. Transport
supplies all coherence maps, including those of the equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Limits MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing A]

variable (k A)

instance bimoduleMonoidalCategory : MonoidalCategory (FiniteBimodule k A) :=
  Monoidal.transport (evaluationEquivalence k A)

/-- Tensoring and evaluation at A are quasi-inverse in this order. -/
abbrev monoidalEquivalence : FiniteBimodule k A ≌ RightExactEnd k A :=
  (evaluationEquivalence k A).symm

instance tensorFunctor_monoidal : (tensorFunctor k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).inverse.Monoidal

instance evaluation_monoidal : (evaluation k A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).functor.Monoidal

instance monoidalEquivalence_functor : (monoidalEquivalence k A).functor.Monoidal :=
  tensorFunctor_monoidal k A

instance monoidalEquivalence_inverse : (monoidalEquivalence k A).inverse.Monoidal :=
  evaluation_monoidal k A

/-- EGNO 2.5.4. The unit and counit are monoidal natural isomorphisms. -/
instance monoidalEquivalence_isMonoidal : (monoidalEquivalence k A).IsMonoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (evaluationEquivalence k A)).symm.IsMonoidal

theorem tensorUnit_V : (𝟙_ (FiniteBimodule k A)).V = regular A := rfl

theorem tensorUnit_action (a : Aᵐᵒᵖ) :
    ((𝟙_ (FiniteBimodule k A)).action a).asHom = (regularEnd A a).asHom := rfl

variable {k A} (M N : FiniteBimodule k A)

/-- Evaluate the inner tensor functor at A before applying the outer one. -/
def tensorObjIso : ((tensorFunctor k A).obj M).obj.obj N.V ≅ (M ⊗ N).V :=
  ((tensorFunctor k A).obj M).obj.mapIso ((FiniteBimodule.forget k A).mapIso (coefficient N))

/-- The canonical family of left-linear maps m ↦ m ⊗ n. -/
def relativePair : N.V →+ (M.V ⟶ (M ⊗ N).V) :=
  (Preadditive.rightComp M.V (tensorObjIso M N).hom).comp (tensorIncl M N.V)

theorem relativePair_eq (y : N.V) :
    relativePair M N y = tensorIncl M N.V y ≫ (tensorObjIso M N).hom := rfl

theorem relativePair_balance (y : N.V) (a : A) :
    relativePair M N (a • y) = (M.action (.op a)).asHom ≫ relativePair M N y := by
  rw [relativePair_eq, tensorIncl_balance, Category.assoc, relativePair_eq]

theorem tensorObjIso_comm (a : Aᵐᵒᵖ) :
    ((tensorFunctor k A).obj M).obj.map (N.action a).asHom ≫ (tensorObjIso M N).hom =
      (tensorObjIso M N).hom ≫ ((M ⊗ N).action a).asHom := by
  let F := ((tensorFunctor k A).obj M).obj
  change F.map _ ≫ F.map (coefficient N).hom.hom =
    F.map (coefficient N).hom.hom ≫ F.map (((evaluation k A).obj
      ((tensorFunctor k A).obj N)).action a).asHom
  rw [← F.map_comp, ← F.map_comp, (coefficient N).hom.comm]

/-- The outer right action is the given action on N. -/
@[reassoc]
theorem relativePair_action (a : Aᵐᵒᵖ) (y : N.V) :
    relativePair M N ((N.action a).asHom.hom.hom y) =
      relativePair M N y ≫ ((M ⊗ N).action a).asHom := by
  rw [relativePair_eq, relativePair_eq, ← tensorIncl_naturality, Category.assoc,
    tensorObjIso_comm, Category.assoc]

/-- This is the usual balanced tensor product on the underlying left modules. -/
theorem relativePair_universal {Y : FGModuleCat.{u} A} (b : N.V →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y) :
    ∃! g : (M ⊗ N).V ⟶ Y, ∀ y, relativePair M N y ≫ g = b y := by
  obtain ⟨g, hg, uniq⟩ := tensorIncl_universal M b hb
  refine ⟨(tensorObjIso M N).inv ≫ g, fun y => ?_, fun f hf => ?_⟩
  · rw [relativePair_eq, Category.assoc, Iso.hom_inv_id_assoc, hg]
  · apply (cancel_epi (tensorObjIso M N).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply uniq
    intro y
    rw [← Category.assoc]
    exact hf y

/-- Two maps out of the tensor product agree if they agree on pure tensors. -/
theorem relativePair_ext {Y : FGModuleCat.{u} A} {f g : (M ⊗ N).V ⟶ Y}
    (h : ∀ y, relativePair M N y ≫ f = relativePair M N y ≫ g) : f = g := by
  let b := (Preadditive.rightComp M.V g).comp (relativePair M N)
  have hb (a : A) (y : N.V) : b (a • y) = (M.action (.op a)).asHom ≫ b y := by
    change relativePair M N (a • y) ≫ g = _ ≫ relativePair M N y ≫ g
    rw [relativePair_balance, Category.assoc]
  exact (relativePair_universal M N b hb).unique h (fun _ => rfl)

/-- Right equivariance descends uniquely to a bimodule map. -/
theorem relativePair_bimodule {P : FiniteBimodule k A} (b : N.V →+ (M.V ⟶ P.V))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y)
    (hr : ∀ (a : Aᵐᵒᵖ) (y : N.V), b ((N.action a).asHom.hom.hom y) = b y ≫ (P.action a).asHom) :
    ∃! g : M ⊗ N ⟶ P, ∀ y, relativePair M N y ≫ g.hom = b y := by
  obtain ⟨g, hg, uniq⟩ := relativePair_universal M N b hb
  refine ⟨⟨g, fun a => relativePair_ext M N (fun y => ?_)⟩, hg,
    fun f hf => FiniteBimodule.hom_ext (uniq f.hom hf)⟩
  rw [← Category.assoc, ← relativePair_action, hg, hr, ← Category.assoc, hg]

variable {M N} {M' N' : FiniteBimodule k A}

theorem tensorObjIso_naturality (p : M ⟶ M') (q : N ⟶ N') :
    (tensorObjIso M N).hom ≫ (p ⊗ₘ q).hom =
      ((tensorFunctor k A).map p).hom.app N.V ≫
        ((tensorFunctor k A).obj M').obj.map q.hom ≫ (tensorObjIso M' N').hom := by
  let F := ((tensorFunctor k A).obj M).obj
  let F' := ((tensorFunctor k A).obj M').obj
  let α := ((tensorFunctor k A).map p).hom
  let β := ((tensorFunctor k A).map q).hom
  change F.map (coefficient N).hom.hom ≫ (β ◫ α).app (regular A) =
    α.app N.V ≫ F'.map q.hom ≫ F'.map (coefficient N').hom.hom
  rw [NatTrans.hcomp_app]
  refine (α.naturality_assoc (coefficient N).hom.hom (F'.map (β.app (regular A)))).trans ?_
  apply congrArg (α.app N.V ≫ ·)
  exact (F'.map_comp _ _).symm.trans
    ((congrArg F'.map (coefficient_naturality q)).trans (F'.map_comp _ _))

/-- The tensor of morphisms sends m ⊗ n to p(m) ⊗ q(n). -/
@[reassoc]
theorem relativePair_tensorHom (p : M ⟶ M') (q : N ⟶ N') (y : N.V) :
    relativePair M N y ≫ (p ⊗ₘ q).hom = p.hom ≫ relativePair M' N' (q.hom.hom.hom y) := by
  rw [relativePair_eq, Category.assoc, tensorObjIso_naturality, tensorIncl_map_assoc,
    tensorIncl_naturality_assoc, relativePair_eq]

/-- The statement over a finite-dimensional algebra. Noetherianity follows from
finite dimension and is used to equip finitely generated modules with kernels. -/
theorem finite_eilenbergWatts (K B : Type u) [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] :
    letI : IsNoetherianRing B := IsNoetherianRing.of_finite K B
    (monoidalEquivalence K B).IsMonoidal ∧ (tensorFunctor K B).Linear K ∧
      (evaluation K B).Linear K := by
  let : IsNoetherianRing B := IsNoetherianRing.of_finite K B
  exact ⟨monoidalEquivalence_isMonoidal K B, tensorFunctor_linear K B, evaluation_linear K B⟩

end CatLib.FiniteEilenbergWatts
