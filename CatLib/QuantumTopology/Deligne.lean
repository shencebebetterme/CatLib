/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:52:23 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import Canon.TensorCat.Deligne
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.SplittingFamily

/-! # The split semisimple Deligne product

The external product in the factorization theorems is specified by its
maps on tensor products of Hom spaces and its finite biproducts. From
these two conditions we recover the simple labels, split semisimplicity,
and the equivalence for CatLib's universal right-exact extension.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory CategoryTheory.Semisimple
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v
section Split
variable {k : Type*} [Field k] {C D A : Type*} [Category.{v} C] [Category.{v} D]
    [Category.{v} A] [Abelian C] [Abelian D] [Abelian A] [Linear k C] [Linear k D] [Linear k A]
    {F : C × D ⥤ A}

/-- The Hom tensor product and the existence of finite sum decompositions
suffice over a splitting field. The target need not be assumed split or
semisimple. No monoidal structures are needed. -/
theorem splitDeligne (h : TensorCat.IsDeligneProduct k F) (sc : IsSplit k C) (sd : IsSplit k D)
    (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y) :
    IsSplit k A ∧ (∀ Z : A, IsFiniteSemisimple Z) ∧
      ∃ e : SimpleClass C × SimpleClass D ≃ SimpleClass A,
        ∀ i j, Nonempty (F.obj (i.rep, j.rep) ≅ (e (i,j)).rep) := by
  let S (p : TensorCat.SimpleClass C × TensorCat.SimpleClass D) := F.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    h.homOrthogonal TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.homOrthogonal_out
  have c (i : TensorCat.SimpleClass C) (f : i.out ⟶ i.out) : ∃ t : k, f = t • 𝟙 i.out :=
    TensorCat.exists_eq_smul_id_of_surjective_algebraMap (sc _).2 f
  have d (j : TensorCat.SimpleClass D) (g : j.out ⟶ j.out) : ∃ t : k, g = t • 𝟙 j.out :=
    TensorCat.exists_eq_smul_id_of_surjective_algebraMap (sd _).2 g
  have s (p) (f : S p ⟶ S p) : ∃ t : k, f = t • 𝟙 (S p) :=
    h.exists_eq_smul_id (c p.1) (d p.2) f
  have z (p) : 𝟙 (S p) ≠ 0 := h.id_ne_zero (id_nonzero _) (id_nonzero _)
  have dec : ∀ Z : A, Nonempty (Decomposition S Z) :=
    h.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.homOrthogonal_out c d
      (fun X => TensorCat.IsSemisimpleObject.nonempty_decomposition ((semisimple_iff C X).mpr (hc X)))
      (fun Y => TensorCat.IsSemisimpleObject.nonempty_decomposition ((semisimple_iff D Y).mpr (hd Y)))
  obtain ⟨ss, simple, inj, surj⟩ := isSemisimple_of_forall_decomposition o s z dec
  refine ⟨?_, fun Z => (semisimple_iff A Z).mp (ss.isSemisimpleObject Z), ?_⟩
  · intro X hx
    obtain ⟨p, ⟨e⟩⟩ := surj X hx
    apply bijective_algebraMap_end_of_forall_exists_smul (id_nonzero X)
    intro f
    obtain ⟨t, ht⟩ := s p (e.inv ≫ f ≫ e.hom)
    exact ⟨t, by simpa using congrArg (fun g => e.hom ≫ g ≫ e.inv) ht.symm⟩
  · let b : TensorCat.SimpleClass C × TensorCat.SimpleClass D ≃ SimpleClass A :=
      Equiv.ofBijective (fun p => SimpleClass.of (S p)) ⟨
        fun p q e => inj p q (SimpleClass.of_eq_iff.mp e), by
          intro i
          obtain ⟨p, ⟨e⟩⟩ := surj i.rep inferInstance
          exact ⟨p, (SimpleClass.of_eq_iff.mpr ⟨e.symm⟩).trans i.of_rep⟩⟩
    refine ⟨((labels C).prodCongr (labels D)).trans b, fun i j => ⟨?_⟩⟩
    exact (F.mapIso ((labelIso C i).prod (labelIso D j))).symm ≪≫
      (SimpleClass.repOfIso (S (labels C i, labels D j))).symm

end Split

/-- Extend the same bifunctor on a chosen CatLib Deligne product. -/
theorem deligneLift {k I J : Type u} [Field k] [Finite I] [Finite J]
    {C D A P : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} A] [Category.{u} P]
    [Abelian C] [Abelian D] [Abelian A] [Abelian P] [Linear k C] [Linear k D] [Linear k A] [Linear k P]
    [LocallyFinite k C] [LocallyFinite k D]
    (T : DeligneTensorProduct.{u,u+1} k C D P) (H : RightExactBilinearFunctor k C D A)
    (c : I ≃ SimpleClass C) (d : J ≃ SimpleClass D)
    (sc : IsSplit k C) (sd : IsSplit k D)
    (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y)
    (h : TensorCat.IsDeligneProduct k H.obj) : (T.lift H).obj.IsEquivalence := by
  obtain ⟨sa, ha, e, rep⟩ := splitDeligne h sc sd hc hd
  exact T.isEquivalence_lift_of_simplePairs H c d sc sd sa hc hd ha
    ((c.prodCongr d).trans e) (fun i j => (rep (c i) (d j)).some)

end CatLib.QuantumTopology
