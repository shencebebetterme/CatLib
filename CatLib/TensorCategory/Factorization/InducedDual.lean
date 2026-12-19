/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:23:06 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DualEvaluation
public import CatLib.TensorCategory.Factorization.InducedModule
public import CatLib.TensorCategory.Module.ImageRelativeTensor
public import CatLib.TensorCategory.Module.BimoduleSubcategory
public import CatLib.TensorCategory.Module.BimoduleComposition

/-! # The dual embedding from change of base on bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open RelativeSequence RightModules tensorByBimodule
attribute [local instance] Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] {C D E : Type*} {B : Type (u+1)}
    [Category.{u} C] [Category.{u} B] [Category.{u} D] [Category.{u} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (j : C ⥤ B) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full] (R : Mon C)


local notation "RM" => RightModules R.X
local notation "S" => j.mapMon.obj R
set_option quotPrecheck false
local notation "W" => RightModules (S).X
local notation "I" => laxImage j R

variable (d : DualModel k C (RightModules R.X) D)
    (b : DualModel k B (RightModules (j.mapMon.obj R).X) E)

omit [IsAlgClosed k] [j.Full] in
/-- Fully faithful base change also detects the zero right module. -/
theorem image_not_zero {m : RM} (hm : ¬ IsZero m) : ¬ IsZero ((I).obj m) := by
  intro z
  apply hm
  apply (IsZero.iff_id_eq_zero m).mpr
  apply Monad.Algebra.Hom.ext
  apply j.map_injective
  change j.map (𝟙 m.A) = j.map (0 : m.A ⟶ m.A)
  rw [j.map_id,j.map_zero]
  exact congrArg Monad.Algebra.Hom.f ((IsZero.iff_id_eq_zero _).mp z)

include d b in
/-- Change of base on endobimodules gives the tensor embedding of duals.
On the embedded modules its action is the original evaluation action. -/
theorem induced_embedding (tc : TransitiveAction C (RM)) (tb : TransitiveAction B (W))
    (nz : ∃ m : RM, ¬ IsZero m) :
    letI := d.evalAction
    letI := b.evalAction
    ∃ (t : D ⥤ E) (_ : t.Monoidal) (_ : t.Additive) (_ : IsTensorFunctor k t) (_ : t.Full),
      ∀ X, Nonempty ((I) ⋙ actionLeft (W) (t.obj X) ≅ actionLeft (RM) X ⋙ (I)) := by
  let := d.evalAction
  let := b.evalAction
  let := d.monoidal
  let := b.monoidal
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k R.X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (S).X
  let := TensorFunctor.colimits (F := j) k
  let : (I).Linear k := ⟨fun {X Y} f r => Monad.Algebra.Hom.ext (j.map_smul r f.f)⟩
  let := (image_exact j R).2
  let r := bimoduleEquivalence k R R
  let s := bimoduleEquivalence k (S) (S)
  let : r.functor.Monoidal := inferInstanceAs (bimoduleEquivalence k R R).functor.Monoidal
  let : s.functor.Monoidal := inferInstanceAs (bimoduleEquivalence k (S) (S)).functor.Monoidal
  let : r.inverse.Monoidal := r.inverseMonoidal
  let : b.equiv.inverse.Monoidal := b.equiv.inverseMonoidal
  let := (Bimodule.mapFullyFaithful (Functor.FullyFaithful.ofFullyFaithful j) R R).full
  let G := r.inverse ⋙ Bimodule.map j R R ⋙ s.functor
  let : G.Full := by unfold G; infer_instance
  let : (reversedFunctor G).Full := by
    constructor
    intro X Y f
    obtain ⟨g,hg⟩ := G.map_surjective f.unmop
    exact ⟨g.mop,Quiver.Hom.unmop_inj hg⟩
  let H := d.equiv.functor ⋙ reversedFunctor G
  let t := H ⋙ b.equiv.inverse
  let U := (rightExactModuleFunctor C (RM) (RM) k).ι ⋙ ModuleFunctor.forget
  let V := unmopFunctor _ ⋙ (rightExactModuleFunctor B (W) (W) k).ι ⋙ ModuleFunctor.forget
  let L := d.equiv.functor ⋙ unmopFunctor _
  let x := Functor.isoWhiskerRight (Functor.isoWhiskerLeft L r.counitIso) U
  let y := Functor.isoWhiskerRight (Functor.isoWhiskerLeft H b.equiv.counitIso) V
  obtain ⟨m,hm⟩ := nz
  let P := L ⋙ r.inverse
  let e : (H ⋙ V) ⋙ (CategoryTheory.evaluation (W) (W)).obj ((I).obj m) ≅
      ((P ⋙ r.functor) ⋙ U) ⋙ (CategoryTheory.evaluation (RM) (RM)).obj m ⋙ (I) :=
    NatIso.ofComponents (fun X => imageIso j (P.obj X) m) (fun f => image_naturality j _ (P.map f) m)
  let v : t ⋙ actionRight E ((I).obj m) ≅ actionRight D m ⋙ (I) :=
    Functor.isoWhiskerRight y ((CategoryTheory.evaluation (W) (W)).obj ((I).obj m)) ≪≫ e ≪≫
      Functor.isoWhiskerRight x ((CategoryTheory.evaluation (RM) (RM)).obj m ⋙ (I))
  obtain ⟨add,tens⟩ := d.tensor_of_intertwiner b tc tb (I) m (image_not_zero j R hm) t v
  refine ⟨t,inferInstance,add,tens,inferInstance,fun X => ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft (I) (y.app X) ≪≫ imageTensor j (P.obj X) ≪≫
    Functor.isoWhiskerRight (x.app X) (I)

end CatLib.FiniteFactorization
