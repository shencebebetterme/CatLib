/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:22:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MonadAlgebras
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Monad.Coequalizer

/-! # Tensoring a functor with an algebra for a monad

For `H : M ⥤ E` with a natural map `t : H(T−) → H`, an algebra `(m,a)`
gives the coequalizer of `t_m, H(a) : H(Tm) ⇉ H(m)`. The construction is
functorial in algebras and preserves colimits preserved by `T` and `H`.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadAlgebras
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {M E : Type*} [Category* M] [Category* E] {T : Monad M} (H : M ⥤ E)
  (t : (T : M ⥤ M) ⋙ H ⟶ H)

/-- The two maps `H(Tm) ⇉ H(m)` come from `t_m` and the algebra action. -/
def actionDiagram : T.Algebra ⥤ WalkingParallelPair ⥤ E where
  obj m := parallelPair (H.map m.a) (t.app m.A)
  map {m n} f := parallelPairHom _ _ _ _ (H.map (T.map f.f)) (H.map f.f)
    (by rw [← H.map_comp, ← H.map_comp, f.h]) (t.naturality f.f).symm
  map_id m := by
    apply NatTrans.ext; funext j; cases j <;> simp [parallelPairHom, parallelPairHomMk]
  map_comp f g := by
    apply NatTrans.ext; funext j; cases j <;> simp [parallelPairHom, parallelPairHomMk]

section Quotient
variable [HasCoequalizers E]

/-- Extension of `H` to monad algebras by `coeq(t_m,H(a))`. -/
def extension : T.Algebra ⥤ E := actionDiagram H t ⋙ colim

/-- The quotient from `H(m)` to the value on `(m,a)`. -/
abbrev quotient (m : T.Algebra) : H.obj m.A ⟶ (extension H t).obj m :=
  coequalizer.π (H.map m.a) (t.app m.A)

@[reassoc] theorem quotient_map {m n : T.Algebra} (f : m ⟶ n) :
    quotient H t m ≫ (extension H t).map f = H.map f.f ≫ quotient H t n := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
  rw [ι_colimMap]
  rfl

instance extension_preserves (J : Type*) [Category* J] [HasColimitsOfShape J M] [HasColimitsOfShape J E]
    [PreservesColimitsOfShape J (T : M ⥤ M)] [PreservesColimitsOfShape J H] :
    PreservesColimitsOfShape J (extension H t) := by
  let : PreservesColimitsOfShape J (actionDiagram H t) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    cases j
    · exact inferInstanceAs (PreservesColimitsOfShape J (T.forget ⋙ (T : M ⥤ M) ⋙ H))
    · exact inferInstanceAs (PreservesColimitsOfShape J (T.forget ⋙ H))
  unfold extension
  infer_instance

/-- If `H` and the forgetful functor are linear, the quotient extension satisfies
`K(r • f) = r • K(f)`. -/
instance extension_linear (k : Type*) [Semiring k] [Preadditive M] [Preadditive E]
    [Preadditive T.Algebra] [Linear k M] [Linear k E] [Linear k T.Algebra]
    [T.forget.Linear k] [H.Linear k] : (extension H t).Linear k where
  map_smul {m n} f r := by
    apply (cancel_epi (quotient H t m)).mp
    rw [quotient_map, Linear.comp_smul, quotient_map, ← Linear.smul_comp]
    change H.map (T.forget.map (r • f)) ≫ _ = (r • H.map (T.forget.map f)) ≫ _
    rw [T.forget.map_smul, H.map_smul]

end Quotient

section FreePresentations
variable {F G : T.Algebra ⥤ E} [PreservesColimitsOfShape WalkingParallelPair F]
  (a : T.free ⋙ F ⟶ T.free ⋙ G)
  (mul : ∀ m, F.map (Monad.FreeCoequalizer.π (T.free.obj m)) ≫ a.app m =
    a.app (T.obj m) ≫ G.map (Monad.FreeCoequalizer.π (T.free.obj m)))

/-- A functor preserving coequalizers takes the free presentation counit
`Free(Um) → m` to an epimorphism. -/
theorem epi_map_freePresentation (m : T.Algebra) : Epi (F.map (Monad.FreeCoequalizer.π m)) :=
  ⟨fun _ _ w => Cofork.IsColimit.hom_ext
    (isColimitCoforkMapOfIsColimit F (Monad.FreeCoequalizer.condition m) (Monad.beckAlgebraCoequalizer m)) w⟩

/-- A transformation on free algebras commuting with monad multiplication
descends across the free presentation of every algebra. -/
def freeDesc (m : T.Algebra) : F.obj m ⟶ G.obj m := by
  let hc := isColimitCoforkMapOfIsColimit F (Monad.FreeCoequalizer.condition m) (Monad.beckAlgebraCoequalizer m)
  refine hc.desc (Cofork.ofπ (a.app m.A ≫ G.map (Monad.FreeCoequalizer.π m)) ?_)
  change F.map (T.free.map m.a) ≫ _ ≫ _ = F.map (Monad.FreeCoequalizer.π (T.free.obj m.A)) ≫ _ ≫ _
  rw [reassoc_of% mul]
  have w := a.naturality m.a
  change F.map (T.free.map _) ≫ _ = _ ≫ G.map (T.free.map _) at w
  rw [reassoc_of% w, ← G.map_comp, ← G.map_comp]
  exact congrArg (fun f => a.app (T.obj m.A) ≫ G.map f) (Monad.FreeCoequalizer.condition m)

@[reassoc] theorem freePresentation_desc (m : T.Algebra) :
    F.map (Monad.FreeCoequalizer.π m) ≫ freeDesc a mul m = a.app m.A ≫ G.map (Monad.FreeCoequalizer.π m) := by
  unfold freeDesc
  exact (isColimitCoforkMapOfIsColimit F (Monad.FreeCoequalizer.condition m)
    (Monad.beckAlgebraCoequalizer m)).fac _ WalkingParallelPair.one

/-- Natural transformations of functors out of the Eilenberg–Moore category
extend from free algebras when they respect multiplication. -/
def extendFreeTransformation : F ⟶ G where
  app := freeDesc a mul
  naturality {m n} f := by
    let p (Z : T.Algebra) := Monad.FreeCoequalizer.π Z
    let := epi_map_freePresentation (F := F) m
    apply (cancel_epi (F.map (p m))).mp
    have w : p m ≫ f = T.free.map f.f ≫ p n := Monad.Algebra.Hom.ext f.h.symm
    rw [← F.map_comp_assoc, w, F.map_comp, Category.assoc, freePresentation_desc,
      freePresentation_desc_assoc, ← G.map_comp, w, G.map_comp]
    exact (reassoc_of% (a.naturality f.f)) _

theorem extendFreeTransformation_free (m : M) : (extendFreeTransformation a mul).app (T.free.obj m) = a.app m := by
  let := epi_map_freePresentation (F := F) (T.free.obj m)
  apply (cancel_epi (F.map (Monad.FreeCoequalizer.π (T.free.obj m)))).mp
  exact (freePresentation_desc a mul _).trans (mul m).symm
end FreePresentations

end CatLib.MonadAlgebras
