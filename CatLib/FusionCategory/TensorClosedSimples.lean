module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # A tensor-closed set of simples containing the unit is dual-closed

The weights `d_j Nᵢⱼˡ d_l` have equal incoming and outgoing total at each label.
A finite set closed under outgoing edges therefore admits no incoming edge.
Apply this at the tensor unit to the edge from the dual of `i`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical

/-- A closed subset of a finite balanced nonnegative flow admits no inflow.
Here `w i j` denotes the mass moving from `i` to `j`. -/
theorem no_inflow_of_no_outflow {I : Type*} [Fintype I] (s : Finset I) (w : I → I → ℝ)
    (pos : ∀ i j, 0 ≤ w i j) (bal : ∀ i, ∑ j, w i j = ∑ j, w j i)
    (closed : ∀ i ∈ s, ∀ j ∉ s, w i j = 0) {i j : I} (hi : i ∈ s) (hj : j ∉ s) :
    w j i = 0 := by
  classical
  have out (l) (hl : l ∈ s) : ∑ m ∈ sᶜ, w l m = 0 :=
    Finset.sum_eq_zero fun m hm => closed l hl m (Finset.mem_compl.mp hm)
  have mass : ∑ l ∈ s, ∑ m ∈ sᶜ, w m l = 0 := by
    have eq : ∑ l ∈ s, ∑ m, w l m = ∑ l ∈ s, ∑ m, w m l := Finset.sum_congr rfl fun l _ => bal l
    have split (f : I → ℝ) : ∑ m, f m = (∑ m ∈ s, f m) + ∑ m ∈ sᶜ, f m := (s.sum_add_sum_compl f).symm
    simp_rw [split] at eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at eq
    have zero := Finset.sum_eq_zero out
    rw [zero, add_zero, Finset.sum_comm] at eq
    linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Finset.sum_nonneg fun m _ => pos m l)).mp mass i hi
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => pos m i)).mp z j (Finset.mem_compl.mpr hj)

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The unit and constituents of products suffice to define a fusion subcategory
on a set of simple classes. Closure under right duals follows from FP balance. -/
def ClosedSimpleClasses.ofTensorClosed (P : SimpleClass C → Prop) (unit : P (fusionUnitClass k))
    (mul : ∀ i j l, P i → P j → fusionMultiplicity k i.rep j.rep l.rep ≠ 0 → P l) :
    ClosedSimpleClasses k C where
  mem := P
  unit := unit
  mul := mul
  dual i hi := by
    classical
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := Fintype.ofFinite (SimpleClass C)
    let d (j : SimpleClass C) := fusionFPDim k j.rep
    let n (j l : SimpleClass C) := (Module.finrank k (l.rep ⟶ i.rep ⊗ j.rep) : ℝ)
    let w j l := d j * n j l * d l
    have row (j) : ∑ l, n j l * d l = d i * d j :=
      (fusionFPDim_sum_simples k _).symm.trans (fusionFPDim_tensor k _ _)
    have col (l) : ∑ j, n j l * d j = d i * d l := by
      have m (j : SimpleClass C) : n j l = Module.finrank k (j.rep ⟶ (i.repᘁ : C) ⊗ l.rep) := by
        change (Module.finrank k (l.rep ⟶ i.rep ⊗ j.rep) : ℝ) = _
        rw [← (tensorLeftHomLinearEquiv k l.rep i.rep (i.repᘁ : C) j.rep).finrank_eq,
          ← simple_hom_finrank_swap k j.rep]
      simp_rw [m]
      rw [← fusionFPDim_sum_simples, fusionFPDim_tensor, fusionFPDim_dual_rep]
    have bal (j) : ∑ l, w j l = ∑ l, w l j := by
      change ∑ l, d j * n j l * d l = ∑ l, d l * n l j * d j
      simp_rw [mul_assoc (d j), mul_comm (d _) (n _ j)]
      rw [← Finset.mul_sum, ← Finset.sum_mul, row, col]
      ring
    by_contra hj
    let u := fusionUnitClass (C := C) k
    let v := fusionDualClass k i
    have z := no_inflow_of_no_outflow (Finset.univ.filter P) w
      (fun j l => mul_nonneg (mul_nonneg (fusionFPDim_rep_pos k j).le (Nat.cast_nonneg _))
        (fusionFPDim_rep_pos k l).le) bal
      (fun j hj l hl => by
        have h : n j l = 0 := by
          apply Nat.cast_eq_zero.mpr
          by_contra h
          exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul i j l hi (Finset.mem_filter.mp hj).2 h⟩)
        simp [w, h])
      (i := u) (j := v) (by simp [u, unit]) (by simpa [v] using hj)
    have nz : 0 < n v u := by
      let := simple_rightDual k i.rep
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
      apply Nat.cast_pos.mpr
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      let e : v.rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
      let f := (fusionUnitClassRepIso k).hom ≫ η_ i.rep (i.repᘁ : C) ≫ i.rep ◁ e.inv
      refine ⟨f, ?_⟩
      have : Mono (η_ i.rep (i.repᘁ : C)) := (coevaluation_mono_evaluation_epi _ _ (id_nonzero i.rep)).1
      have : Mono f := by dsimp [f]; infer_instance
      exact fun hz => id_nonzero u.rep ((cancel_mono f).mp (by simp [hz]))
    exact (mul_pos (mul_pos (fusionFPDim_rep_pos k v) nz) (fusionFPDim_rep_pos k u)).ne' z

/-- Use the inherited tensor on a full subcategory described by an equivalent
object predicate. Duals, abelian structure and finiteness come from its simple support. -/
@[instance_reducible] def ClosedSimpleClasses.fusionCategoryOfProperty
    (S : ClosedSimpleClasses k C) (P : ObjectProperty C) [P.IsMonoidal] (same : P = S.property) :
    FusionCategory k P.FullSubcategory := by
  let m : MonoidalCategory P.FullSubcategory := inferInstance
  have ex : ∃ t : FusionCategory k P.FullSubcategory, t.monoidal = m := by
    subst P
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := Fintype.ofFinite (SimpleClass C)
    exact ⟨S.fusionCategory, rfl⟩
  let t := ex.choose
  have hm : t.monoidal = m := ex.choose_spec
  -- Expose the given tensor definitionally even when the predicate equality uses propext.
  let copy (m' : MonoidalCategory P.FullSubcategory) (e : t.monoidal = m') :
      FusionCategory k P.FullSubcategory := {
    abelian := t.abelian
    linear := t.linear
    monoidal := m'
    rigid := e ▸ t.rigid
    monoidalPreadditive := e ▸ t.monoidalPreadditive
    toIsMultitensorCategory := by subst m'; exact t.toIsMultitensorCategory
    toFiniteAbelianCategory := t.toFiniteAbelianCategory
    toIsTensorCategory := by subst m'; exact t.toIsTensorCategory
    toIsMultifusionCategory := by subst m'; exact t.toIsMultifusionCategory }
  exact copy m hm

end CatLib
