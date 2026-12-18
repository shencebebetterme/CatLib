/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:38:40 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Translation
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.ExactFactorization

/-! # Regular extensions give exact factorizations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
open scoped CategoryTheory.Prod TensorProduct
open ClosedSimpleClasses
variable [Fintype (SimpleClass B)] [i.Full] {q : C ⥤ B} [q.Monoidal] [q.Additive] [q.Linear k]

omit [IsAlgClosed k] [Fintype (SimpleClass B)] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [LinearModuleCategory A M k] [LinearModuleCategory B N k] [i.Additive] [i.Full] [i.Monoidal]
    [IsTensorFunctor k i] [q.Monoidal] [q.Additive] [q.Linear k] in
theorem mixed_orbit (e : Extends i T) {m : M}
    (u : ∀ X, q.obj X ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,m)) (Y : A) (X : C) :
    Nonempty ((i.obj Y ⊗ q.obj X) ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,Y ⊙ₗ m)) := by
  obtain ⟨R,_,_,_,comm,t⟩ := e.translate X
  let v (n : M) : R.obj ((slice T).obj n) ≅ T.tensor.obj.obj (X,n) :=
    (t (𝟙_ C) n).some ≪≫ (Prod.sectL C n ⋙ T.tensor.obj).mapIso (λ_ X)
  exact ⟨αₗ _ _ _ ≪≫ (actionLeft N (i.obj Y)).mapIso (u X ≪≫ (v m).symm) ≪≫
    (comm _ _).some.symm ≪≫ R.mapIso (e.restrict Y m).some ≪≫ v _⟩

omit [Fintype (SimpleClass B)] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [LinearModuleCategory A M k] [IsAlgClosed k] [i.Additive] [i.Monoidal]
    [IsTensorFunctor k i] [i.Full] [q.Linear k] in
theorem orbit_intersection (e : Extends i T) {m : M}
    (u : ∀ X, q.obj X ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,m))
    (ff : q.FullyFaithful) (s : SimpleClass B)
    (a : i.essImage s.rep) (b : q.essImage s.rep) (hm : ¬ IsZero m) :
    s = fusionUnitClass k := by
  obtain ⟨Y,⟨f⟩⟩ := a
  obtain ⟨X,⟨g⟩⟩ := b
  let := ff.full
  let := ff.faithful
  let (X : C) : Projective X := FusionCategory.projective k X
  let := (exact_of_all_projective q).1
  let := Simple.of_iso g
  let := FusionCategory.simpleUnit (C := B) k
  let := q.simple_of_simple_obj X
  let := FusionCategory.simpleUnit (C := C) k
  let w := (slice T).obj m
  let j := (e.restrict Y m).some.symm ≪≫ (actionRight B w).mapIso (f ≪≫ g.symm) ≪≫ u X
  have nz : ¬ IsZero (T.tensor.obj.obj (X,m)) := by
    intro z
    exact Simple.not_isZero (q.obj X)
      (actionRight_detects_zero (C := B) w (slice_nonzero hm) _ (z.of_iso (u X)))
  have h : ∃ p : 𝟙_ C ⟶ X, p ≠ 0 := by
    by_contra! all
    obtain ⟨r,hr⟩ := (T.exteriorHomEquiv (𝟙_ C) X (Y ⊙ₗ m) m).surjective j.hom
    have z : r = 0 := by
      clear hr
      induction r using TensorProduct.inductionOn with
      | tmul x y => rw [all x,TensorProduct.zero_tmul]
      | add _ _ ha hb => rw [ha,hb,add_zero]
    rw [z,map_zero] at hr
    exact nz (IsZero.of_epi_eq_zero j.hom hr.symm)
  obtain ⟨p,hp⟩ := h
  let := isIso_of_hom_simple hp
  refine s.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ?_)
  exact ⟨g.symm ≪≫ q.mapIso (asIso p).symm ≪≫ (Functor.Monoidal.εIso q).symm⟩

omit [Fintype (SimpleClass B)] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
theorem factor_of_orbit (e : Extends i T) {m : M}
    [(actionRight A m).IsEquivalence] [(actionRight B ((slice T).obj m)).IsEquivalence]
    (u : ∀ X, q.obj X ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,m))
    (ff : q.FullyFaithful) (hm : ¬ IsZero m) :
    (FusionImage.classes k i (Functor.FullyFaithful.ofFullyFaithful i)).ExactFactorization
      (FusionImage.classes k q ff) := by
  refine ⟨?_,fun s a b => orbit_intersection e u ff s a b hm⟩
  intro s
  let F := actionRight B ((slice T).obj m)
  let G := actionRight A m
  let := simple_obj F s.rep
  obtain ⟨X,t,sX,st,⟨v⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed C k) (F.obj s.rep)
  let Y := G.objPreimage t
  let a : G.obj Y ≅ t := G.objObjPreimageIso t
  let : Simple Y := (simple_obj_iff G Y).mp (Simple.of_iso a)
  let := FusionImage.simple k i (Functor.FullyFaithful.ofFullyFaithful i) Y
  let := FusionImage.simple k q ff X
  let b := SimpleClass.repOfIso (i.obj Y)
  let c := SimpleClass.repOfIso (q.obj X)
  let d : F.obj (i.obj Y ⊗ q.obj X) ≅ F.obj s.rep :=
    (mixed_orbit e u Y X).some ≪≫ (Prod.sectR X M ⋙ T.tensor.obj).mapIso a ≪≫ v
  let r := (F.preimageIso d).symm ≪≫ tensorIso b.symm c.symm
  exact ⟨_,_,⟨Y,⟨b.symm⟩⟩,⟨X,⟨c.symm⟩⟩,Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨r.hom,fun z => id_nonzero s.rep (by simpa [z] using r.hom_inv_id.symm)⟩⟩

omit [Fintype (SimpleClass B)] in
/-- A regular extension with commuting right translations is an exact
factorization. The other factor is constructed by evaluating those translations. -/
theorem regular_factorization (h : IsExact i T) (e : Extends i T)
    (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
    (ta : TransitiveAction A M) (m : M) [(actionRight A m).IsEquivalence]
    (r : Translations B T) :
    ∃ (q : C ⥤ B) (_ : q.Monoidal) (_ : q.Additive) (_ : q.Linear k) (ff : q.FullyFaithful),
      (FusionImage.classes k i (Functor.FullyFaithful.ofFullyFaithful i)).ExactFactorization
        (FusionImage.classes k q ff) := by
  let := FusionCategory.simpleUnit (C := A) k
  let : Simple ((𝟙_ A) ⊙ₗ m) := simple_obj (actionRight A m) (𝟙_ A)
  let : Simple m := Simple.of_iso (λₗ[A] m).symm
  let := orbit_equivalence i T lin m h e ta (Simple.not_isZero _)
  obtain ⟨q,⟨_⟩,_,_,⟨ff⟩,⟨u⟩⟩ := r.embedding m
  exact ⟨q,inferInstance,inferInstance,inferInstance,ff,
    factor_of_orbit e (m := m) (fun X => u.app X) ff (Simple.not_isZero _)⟩

end RelativeSequence
end CatLib
