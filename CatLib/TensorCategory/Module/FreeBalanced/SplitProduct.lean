/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:53:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Glue
public import CatLib.TensorCategory.Module.FreeBalanced.Lift

/-! # Balanced products from one-sided sections on summands -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {T : BalancedBifunctor C M N P} {L : ObjectProperty M} {Q : ObjectProperty P}
namespace Splitting
variable {I : Type*} [Abelian M] [Abelian P] [Preadditive D]
    {A : I → Topologizing M} {E : I → Topologizing P}
    (d : Topologizing.Decomposition A) (r : Topologizing.Decomposition E)
    (s : ∀ i, Splitting T (A i).obj (E i).obj)

include d s in
theorem extend_iso [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
    (B : BalancedBifunctor C M N D) [∀ n, (B.first n).Additive]
    (F : P ⥤ D) [∀ n, ((T.postcompose F).first n).Additive]
    (e : ∀ i, (s i).R ⋙ B.second (s i).U ≅ (E i).obj.ι ⋙ F) :
    Nonempty (B ≅ T.postcompose F) := by
  let j (n : N) := d.glueNatIso (F := B.first n) (G := (T.postcompose F).first n)
    (fun i => (s i).firstIso B (e i) n)
  have t {i m} (a : (A i).obj m) (n : N) :
      (j n).hom.app m = ((s i).compare a B (e i) n).hom :=
    d.glueNat_app (F := B.first n) (G := (T.postcompose F).first n)
      (fun i => ((s i).firstIso B (e i) n).hom) a
  apply exists_glue d j
  · intro i m a n q g
    rw [t a,t a]
    exact (s i).compare_natural a a B (e i) (𝟙 m) g
  · intro i m a c n
    rw [t a,t ((s i).closed a c)]
    exact (s i).compare_balance a B (e i) c n

variable [Preadditive N] {k : Type*} [Field k] [Linear k M] [Linear k N] [Linear k P] [Linear k D]
    (t : bilinearBalanced k T)
include r s t

theorem faithful : (balancedRestriction D T t).Faithful where
  map_injective {F G} u v h := by
    have := F.property.1
    apply ObjectProperty.hom_ext
    apply r.nat_ext
    intro i x a
    exact (s i).detect (fun m n =>
      NatTrans.congr_app (congrArg (fun z => z.hom.hom) h) (m,n)) a

include d in
theorem full : (balancedRestriction D T t).Full where
  map_surjective {F G} u := by
    have := F.property.1
    have := G.property.1
    let v := r.glueNat (F := F.obj) (G := G.obj) (fun i => (s i).lift u.hom)
    refine ⟨ObjectProperty.homMk v,ObjectProperty.hom_ext _ (Hom.ext ?_)⟩
    ext ⟨m,n⟩
    let B := T.postcompose F.obj
    let H := T.postcompose G.obj
    have : (B.first n).Additive := (bilinear_post D T t F.obj F.property).1 n |>.1
    suffices h : Functor.whiskerLeft (T.first n) v =
        Functor.whiskerLeft (Prod.sectL M n) u.hom.hom from NatTrans.congr_app h m
    apply d.nat_ext (F := B.first n) (G := H.first n)
    intro i p a
    exact (r.glueNat_app (F := F.obj) (G := G.obj)
      (fun i => ((s i).lift u.hom)) ((s i).act a n)).trans ((s i).lift_eq a u.hom n)

variable [HasFiniteBiproducts D] [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
    [∀ i, (s i).R.Additive] [∀ i, (s i).R.Linear k]
include d

theorem essSurj : (balancedRestriction D T t).EssSurj where
  mem_essImage B := by
    have (n : N) : (B.obj.first n).Additive := (B.property.1 n).1
    have (m : M) : (B.obj.second m).Additive := (B.property.2 m).1
    have (m : M) : (B.obj.second m).Linear k := (B.property.2 m).2
    let V (i : I) := (s i).R ⋙ B.obj.second (s i).U
    let F := r.glue k V
    have h : linearFunctors k P D F := ⟨inferInstance,inferInstance⟩
    have (n : N) : ((T.postcompose F).first n).Additive :=
      (bilinear_post D T t F h).1 n |>.1
    obtain ⟨e⟩ := extend_iso d s B.obj F fun i => (r.glueIso k V i).symm
    exact ⟨⟨F,h⟩,⟨ObjectProperty.isoMk _ e.symm⟩⟩

theorem universal : (balancedRestriction D T t).IsEquivalence :=
  { full := full d r s t, faithful := faithful r s t, essSurj := essSurj d r s t }

end Splitting
end CatLib.BalancedBifunctor
