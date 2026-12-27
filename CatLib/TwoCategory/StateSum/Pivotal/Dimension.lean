/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:02:13 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.DimensionLinked
public import CatLib.TwoCategory.StateSum.TenJ.Colors

/-! # Dimension by precomposition

Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, Proposition B.3 and Corollary B.4. Transposing the
multiplicity matrix allows an arbitrary source from the outset.
We then resolve the target into simple summands. The number of simple
objects per component cancels exactly against the edge weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface.Circular
open CategoryTheory Bicategory Gray TenJ
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {S : Surface G} (c : S.Circular)
  (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
  {A Y : B} [Fintype (Edge B)] [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ A))]

include c

/-- For a simple target each colour in its component contributes
`dim(f) / n(Y)`, and the remaining colours contribute zero. -/
theorem precomposition_simple [SimpleObject Y] (f : A ⟶ Y) :
    ∑ x : Edge B, (∑ g : SimpleClass (x.obj ⟶ A),
      S.dim k lin g.rep * S.dim k lin (g.rep ≫ f)) * x.weight k S lin = S.dim k lin f := by
  let I := {x : Edge B // x.component k = componentOf k Y}
  obtain ⟨x₀,h₀⟩ := Edge.onto k (componentOf k Y)
  let : Nonempty I := ⟨⟨x₀,h₀⟩⟩
  have n : (Fintype.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := I)).ne'
  have eq (x : Edge B) :
      (∑ g : SimpleClass (x.obj ⟶ A),
        S.dim k lin g.rep * S.dim k lin (g.rep ≫ f)) * x.weight k S lin =
      if x.component k = componentOf k Y then S.dim k lin f / (Fintype.card I : k) else 0 := by
    split_ifs with h
    · have d : x.count k = Fintype.card I := by
        rw [Edge.count, h]
        exact Nat.card_eq_fintype_card (α := I)
      have t := (componentOf_eq_iff k x.obj Y).mp h
      have a := x.sphere_ne_zero k S lin
      have b := loopDim_ne_zero k x.obj
      rw [c.dim_sum_linked k lin t, Edge.weight, Edge.denominator, d]
      change loopDim k x.obj * x.sphere k S lin * S.dim k lin f * _ = _
      field_simp
    · rw [dim_sum_unlinked (S := S) k lin (mt (componentOf_eq_iff k x.obj Y).mpr h),
        zero_mul]
  rw [Finset.sum_congr rfl (fun x _ => eq x), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  exact mul_div_cancel₀ _ n

/-- Douglas–Reutter B.3. Sum over representatives of all simple regions
`X` and all simple incoming arrows `g : X ⟶ A`. Neither `A` nor `Y`
needs to be simple. The front cut suffices. -/
theorem precomposition (f : A ⟶ Y) :
    ∑ x : Edge B, (∑ g : SimpleClass (x.obj ⟶ A),
      S.dim k lin g.rep * S.dim k lin (g.rep ≫ f)) * x.weight k S lin = S.dim k lin f := by
  obtain ⟨n,D,s,⟨p⟩⟩ := FinitePresemisimple.decomposition (k := k) Y
  let := s
  let r (i : Fin n) := S.dim k lin (p.ι₀ i) / S.dim k lin (𝟙 (D i))
  have resolve {X : B} (g : X ⟶ A) :
      S.dim k lin (g ≫ f) = ∑ i, S.dim k lin (g ≫ (f ≫ p.π i)) * r i := by
    rw [S.dim_sum_target k lin p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.dim_comp, S.dim_iso k lin (α_ g f (p.π i)), mul_div_assoc]
  have step (x : Edge B) :
      (∑ g : SimpleClass (x.obj ⟶ A),
        S.dim k lin g.rep * S.dim k lin (g.rep ≫ f)) * x.weight k S lin =
      ∑ i, ((∑ g : SimpleClass (x.obj ⟶ A),
        S.dim k lin g.rep * S.dim k lin (g.rep ≫ (f ≫ p.π i))) *
          x.weight k S lin) * r i := by
    simp_rw [resolve, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [Finset.sum_congr rfl (fun x _ => step x), Finset.sum_comm, S.dim_sum_target k lin p f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, c.precomposition_simple k lin,
    S.dim_comp k lin (f ≫ p.π i) (p.ι₀ i), mul_div_assoc]

/-- Douglas–Reutter B.4. The sphere value at `A` is the weighted sum
of the squared dimensions of all simple incoming strands. -/
theorem incoming (A : B) [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ A))] :
    ∑ x : Edge B, (∑ g : SimpleClass (x.obj ⟶ A), S.dim k lin g.rep ^ 2) *
      x.weight k S lin = S.dim k lin (𝟙 A) := by
  simpa only [S.dim_iso k lin (ρ_ _), sq] using c.precomposition k lin (𝟙 A)

end CatLib.TwoCategory.StateSum.Surface.Circular
