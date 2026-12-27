/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:52:32 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Strands

/-! # Geometric braids as graphs without a numbering

The graph determines a family of strands uniquely once the numbering at the
bottom is fixed. Equality in the group of strand classes is precisely continuous
deformability of these graphs through disjoint strand families, with no numbering
assumed on the deforming family.
-/

@[expose] public section

open Function Equiv
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ}

theorem sort_eq_of_range {a b : Ordered n} (h : Set.range a.val = Set.range b.val) :
    sort a = sort b := by
  have he (i) : ∃ j, b.val j = a.val i := (Set.ext_iff.mp h (a.val i)).mp ⟨i,rfl⟩
  choose f hf using he
  have hi : Injective f := fun i j hij => a.property
    ((hf i).symm.trans ((congrArg b.val hij).trans (hf j)))
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hp : relabel p b = a := Subtype.ext (funext hf)
  exact (congrArg sort hp.symm).trans (sort_relabel _ _)

/-- The union of the graphs of the individual strands. -/
def drawing (f : I → Ordered n) : Set (ℂ × I) :=
  {p | p.1 ∈ Set.range (f p.2).val}

theorem sort_eq_of_drawing {f g : I → Ordered n} (h : drawing f = drawing g) :
    sort ∘ f = sort ∘ g := by
  funext t
  apply sort_eq_of_range
  ext z
  exact Set.ext_iff.mp h (z,t)

theorem Strands.carrier_injective : Injective (carrier (n := n)) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  have hpq := isCoveringMap_sort.eq_of_comp_eq p.continuous q.continuous
    (sort_eq_of_drawing (f := p) (g := q) h) 0 (p.source.trans q.source.symm)
  obtain rfl : x = y := Subtype.ext (p.target.symm.trans ((congrFun hpq 1).trans q.target))
  exact congrArg (Strands.mk _) (Path.ext hpq)

theorem existsUnique_drawing (f : I → Ordered n) (hf : Continuous f)
    (h0 : sort (f 0) = base n) (h1 : sort (f 1) = base n) :
    ∃! a : Strands n, a.carrier = drawing f := by
  let γ : Path (base n) (base n) := ⟨⟨sort ∘ f, continuous_sort.comp hf⟩,h0,h1⟩
  obtain ⟨a,ha⟩ := exists_strands γ
  have he : a.carrier = drawing f := by
    rw [a.carrier_eq_graph,ha]
    ext p
    change (∃ i, (sort (f p.2)).val i = p.1) ↔ ∃ i, (f p.2).val i = p.1
    obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort (f p.2) = sort (f p.2))
    rw [hq]
    exact q.surjective.exists (p := fun i => (sort (f p.2)).val i = p.1)
  exact ⟨a,he,fun b hb => Strands.carrier_injective (hb.trans he.symm)⟩

/-- A family of drawings with unordered ends fixed throughout. -/
def Deforms (A B : Set (ℂ × I)) (n : ℕ) : Prop :=
  ∃ H : I × I → Ordered n, Continuous H ∧
    (∀ s, sort (H (s,0)) = base n ∧ sort (H (s,1)) = base n) ∧
      drawing (fun t => H (0,t)) = A ∧ drawing (fun t => H (1,t)) = B

theorem mkClass_eq_iff_deforms (a b : Strands n) :
    a.mkClass = b.mkClass ↔ Deforms a.carrier b.carrier n := by
  constructor
  · obtain ⟨x,p⟩ := a
    obtain ⟨y,q⟩ := b
    intro h
    obtain rfl : x = y := (StrandClass.mk.inj h).1
    obtain ⟨H⟩ : p.Homotopic q :=
      Path.Homotopic.Quotient.eq.mp (eq_of_heq (StrandClass.mk.inj h).2)
    refine ⟨H,H.continuous,fun s => ?_,?_,?_⟩
    · rw [H.eq_fst s (x := 0) (by simp),H.eq_fst s (x := 1) (by simp),Path.coe_toContinuousMap,p.source,p.target]
      exact ⟨(origin n).property,x.property⟩
    · simp only [H.apply_zero];rfl
    · simp only [H.apply_one];rfl
  · rintro ⟨H,hc,he,h0,h1⟩
    have h : a.forget.Homotopic b.forget := by
      refine ⟨{
        toFun := sort ∘ H
        continuous_toFun := continuous_sort.comp hc
        map_zero_left := fun t => congrFun (sort_eq_of_drawing
          (f := fun t => H (0,t)) (g := a.path) h0) t,
        map_one_left := fun t => congrFun (sort_eq_of_drawing
          (f := fun t => H (1,t)) (g := b.path) h1) t,
        prop' := ?_ }⟩
      rintro s t (rfl|rfl)
      · exact (he s).1.trans a.forget.source.symm
      · exact (he s).2.trans a.forget.target.symm
    apply StrandClass.forget_injective
    exact congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
      (Path.Homotopic.Quotient.eq.mpr h)

end
end CatLib.PlaneConfiguration
