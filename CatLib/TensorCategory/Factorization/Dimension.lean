/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:44:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Simple
public import CatLib.TensorCategory.Factorization.CoverEquivalence

/-! # The dimension criterion for exact factorizations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- All simples lie in the two-sided orbit of the unit. -/
structure Exact (i : A ⥤ B) (j : C ⥤ B) : Prop where
  disjoint : Disjoint (k := k) i j
  exact : TwoSidedExact (k := k) i j
  generate : ∀ s : SimpleClass B, Orbit (k := k) i j s.rep

/-- Multiplication identifies the simple objects and their covers. -/
def Matching (i : A ⥤ B) (j : C ⥤ B) : Prop :=
  ∃ e : SimpleClass A × SimpleClass C ≃ SimpleClass B, ∀ p,
    Nonempty ((e p).rep ≅ i.obj p.1.rep ⊗ j.obj p.2.rep) ∧
    Nonempty ((SimpleProjectiveCovers.choose k B).obj (e p) ≅
      i.obj ((SimpleProjectiveCovers.choose k A).obj p.1) ⊗
        j.obj ((SimpleProjectiveCovers.choose k C).obj p.2))

variable (d : Disjoint (k := k) i j) (h : TwoSidedExact (k := k) i j)

/-- The inclusion of simple pairs in the ambient simple spectrum. -/
def labels (d : Disjoint (k := k) i j) (h : TwoSidedExact (k := k) i j) : SimpleClass A × SimpleClass C ↪ SimpleClass B := by
  let (X : A) (Y : C) [Simple X] [Simple Y] := simple_pair d h X Y
  refine ⟨fun p => SimpleClass.of (i.obj p.1.rep ⊗ j.obj p.2.rep), ?_⟩
  intro p q eq
  obtain ⟨u⟩ := SimpleClass.of_eq_iff.mp eq
  obtain ⟨a,b⟩ := unique_pair d (f := u.hom)
    (fun z => id_nonzero (i.obj p.1.rep ⊗ j.obj p.2.rep) (by simpa [z] using u.hom_inv_id.symm))
  exact Prod.ext (by simpa using SimpleClass.of_eq_iff.mpr a)
    (by simpa using SimpleClass.of_eq_iff.mpr b)

def repIso (p : SimpleClass A × SimpleClass C) :
    (labels d h p).rep ≅ i.obj p.1.rep ⊗ j.obj p.2.rep := by
  let := simple_pair d h p.1.rep p.2.rep
  exact SimpleClass.repOfIso (i.obj p.1.rep ⊗ j.obj p.2.rep)

def coverIso (p : SimpleClass A × SimpleClass C) :
    (SimpleProjectiveCovers.choose k B).obj (labels d h p) ≅
      i.obj ((SimpleProjectiveCovers.choose k A).obj p.1) ⊗
        j.obj ((SimpleProjectiveCovers.choose k C).obj p.2) :=
  (((SimpleProjectiveCovers.choose k B).isCover (labels d h p)).nonempty_iso k
    ((cover_pair d h ((SimpleProjectiveCovers.choose k A).isCover p.1)
      ((SimpleProjectiveCovers.choose k C).isCover p.2)).post (repIso d h p).symm)).some

theorem orbit_iff (s : SimpleClass B) :
    Orbit (k := k) i j s.rep ↔ s ∈ Set.range (labels d h) := by
  constructor
  · intro z
    obtain ⟨P,Q,_,_,p,ep⟩ := h.quotient z
    obtain ⟨U,V,su,sv,f,nf⟩ := simple_probe (k := k) p
      (fun eq => Simple.not_isZero s.rep (IsZero.of_epi_eq_zero p eq))
    let := simple_pair d h U V
    let := isIso_of_hom_simple nf
    let a := (SimpleClass.of U,SimpleClass.of V)
    refine ⟨a,?_⟩
    have eq := SimpleClass.of_eq_iff.mpr ⟨repIso d h a ≪≫
      tensorIso (i.mapIso (SimpleClass.repOfIso U)) (j.mapIso (SimpleClass.repOfIso V)) ≪≫ asIso f⟩
    simpa using eq
  · rintro ⟨p,rfl⟩
    exact ⟨_,_,_,(repIso d h p).hom,𝟙 _,inferInstance,inferInstance⟩

theorem Exact.matching (a : Exact (k := k) i j) : Matching (k := k) i j := by
  let l := labels a.disjoint a.exact
  have onto : Function.Surjective l := fun s => (orbit_iff a.disjoint a.exact s).mp (a.generate s)
  exact ⟨Equiv.ofBijective l ⟨l.injective,onto⟩,fun p =>
    ⟨⟨repIso a.disjoint a.exact p⟩,⟨coverIso a.disjoint a.exact p⟩⟩⟩

/-- The FP dimension of the simple spectrum in the orbit. -/
theorem orbit_dimension [Fintype (SimpleClass A)] [Fintype (SimpleClass C)] :
    ∑ s ∈ Finset.univ.map (labels d h), fpDim k s.rep *
      fpDim k ((SimpleProjectiveCovers.choose k B).obj s) =
    globalFPDim k A * globalFPDim k C := by
  rw [Finset.sum_map,globalFPDim_eq_sum,globalFPDim_eq_sum,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fpDim_iso k (repIso d h (x,y)),fpDim_iso k (coverIso d h (x,y)),fpDim_tensor,fpDim_tensor,
    (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
  exact mul_mul_mul_comm _ _ _ _

include d h in
/-- Corollary 3.8 for trivial intersection and Theorem 3.11(2)–(3). -/
theorem dimension_criterion :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B ∧
    (Exact (k := k) i j ↔ globalFPDim k B = globalFPDim k A * globalFPDim k C) := by
  let := FiniteAbelianCategory.finite_simples (C := A) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass B)
  let := Fintype.ofFinite (SimpleClass C)
  let S := Finset.univ.map (labels d h)
  let w (s : SimpleClass B) := fpDim k s.rep * fpDim k ((SimpleProjectiveCovers.choose k B).obj s)
  have pos (s : SimpleClass B) : 0 < w s := mul_pos (fpDim_of_nonzero k (Simple.not_isZero _))
    (fpDim_of_nonzero k (((SimpleProjectiveCovers.choose k B).isCover s).indecomposable k).1)
  have mem (s : SimpleClass B) : s ∈ S ↔ Orbit (k := k) i j s.rep := by
    simp [S,orbit_iff d h,Set.mem_range]
  rw [← orbit_dimension d h,globalFPDim_eq_sum]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun s _ _ => (pos s).le),fun a => ?_,fun eq => ⟨d,h,fun s => ?_⟩⟩
  · have e : S = Finset.univ := Finset.eq_univ_of_forall (fun s => (mem s).mpr (a.generate s))
    rw [show Finset.univ.map (labels d h) = _ from e]
  · apply (mem s).mp
    by_contra n
    exact (Finset.sum_lt_sum_of_subset (f := w) (Finset.subset_univ S) (Finset.mem_univ s)
      n (pos s) (fun t _ _ => (pos t).le)).ne eq.symm

end FiniteFactorization
end CatLib
