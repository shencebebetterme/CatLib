/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/PlaneBraid and Braid/Artin.
-/
module

public import CatLib.BraidGroup.Configuration.Reduction
public import Mathlib.Algebra.Group.TransferInstance

/-! # Geometric braids

Fix the bottom numbering once and for all. A geometric braid is a path of labelled
configurations which ends at some point of the fibre. The quotient by strand homotopy
uses Mathlib's path homotopy quotient at each possible endpoint.
-/

@[expose] public section

open Function Equiv Filter Topology MulOpposite
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {n : ℕ}

abbrev Fiber (n : ℕ) := (sort (n := n)) ⁻¹' {base n}

def origin (n : ℕ) : Fiber n := ⟨ordered (base n),sort_ordered _⟩

structure Strands (n : ℕ) where
  endpoint : Fiber n
  path : Path (origin n).val endpoint.val

structure StrandClass (n : ℕ) where
  endpoint : Fiber n
  path : Path.Homotopic.Quotient (origin n).val endpoint.val

def Strands.mkClass (a : Strands n) : StrandClass n := ⟨a.endpoint,pathClass a.path⟩

def Strands.forget (a : Strands n) : Path (base n) (base n) :=
  (a.path.map continuous_sort).cast (origin n).property.symm a.endpoint.property.symm

def StrandClass.forget (a : StrandClass n) : Loops n :=
  op (FundamentalGroup.fromPath
    ((a.path.map ⟨sort,continuous_sort⟩).cast (origin n).property.symm a.endpoint.property.symm))

def Strands.carrier (a : Strands n) : Set (ℂ × I) :=
  {p | ∃ i, (a.path p.2).val i = p.1}

def graph (γ : Path (base n) (base n)) : Set (ℂ × I) :=
  {p | ∃ i, (γ p.2).val i = p.1}

theorem Strands.carrier_eq_graph (a : Strands n) : a.carrier = graph a.forget := by
  ext p
  change (∃ i, (a.path p.2).val i = p.1) ↔ ∃ i, (sort (a.path p.2)).val i = p.1
  obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort (a.path p.2) = sort (a.path p.2))
  rw [hq]
  symm
  exact q.surjective.exists (p := fun j => (sort (a.path p.2)).val j = p.1)

theorem StrandClass.transports (a : StrandClass n) :
    isCoveringMap_sort.monodromy (FundamentalGroup.toPath a.forget.unop) (origin n) = a.endpoint := by
  apply isCoveringMap_sort.monodromy_eq_of_map_eq a.path
  change _ = ((a.path.map ⟨sort,continuous_sort⟩).cast _ _).cast _ _
  erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]

theorem StrandClass.forget_injective : Injective (forget (n := n)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have he : x = y := (transports ⟨x,a⟩).symm.trans
    ((congrArg (fun t : Loops n =>
      isCoveringMap_sort.monodromy (FundamentalGroup.toPath t.unop) (origin n)) h).trans
      (transports ⟨y,b⟩))
  subst y
  congr 1
  apply isCoveringMap_sort.injective_path_homotopic_map
  have d := congrArg (fun t : Loops n =>
    (FundamentalGroup.toPath t.unop).cast (origin n).property x.property) h
  change ((a.map ⟨sort,continuous_sort⟩).cast _ _).cast _ _ =
    ((b.map ⟨sort,continuous_sort⟩).cast _ _).cast _ _ at d
  erw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl,Path.Homotopic.Quotient.cast_rfl_rfl] at d
  exact d

theorem exists_strands (γ : Path (base n) (base n)) : ∃ a : Strands n, a.forget = γ := by
  let f := isCoveringMap_sort.liftPath γ.toContinuousMap (origin n).val
    (γ.source.trans (origin n).property.symm)
  have hf : sort ∘ f = γ := isCoveringMap_sort.liftPath_lifts ..
  have h0 : f 0 = (origin n).val := isCoveringMap_sort.liftPath_zero ..
  have h1 : sort (f 1) = base n := (congrFun hf 1).trans γ.target
  exact ⟨⟨⟨f 1,h1⟩,⟨f,h0,rfl⟩⟩,Path.ext hf⟩

def strandEquiv (n : ℕ) : StrandClass n ≃ Loops n :=
  Equiv.ofBijective StrandClass.forget ⟨StrandClass.forget_injective,by
    intro b
    obtain ⟨γ,hγ⟩ : ∃ γ, pathClass γ = FundamentalGroup.toPath b.unop := Quotient.exists_rep _
    obtain ⟨a,rfl⟩ := exists_strands γ
    exact ⟨a.mkClass,congrArg (fun q => op (FundamentalGroup.fromPath q)) hγ⟩⟩

instance : Group (StrandClass n) := (strandEquiv n).group

def strandMulEquiv (n : ℕ) : Loops n ≃* StrandClass n := (strandEquiv n).mulEquiv.symm

theorem exists_graph (γ : Path (base n) (base n)) :
    ∃ a : Strands n, a.carrier = graph γ ∧ strandMulEquiv n (loop γ) = a.mkClass := by
  obtain ⟨a,rfl⟩ := exists_strands γ
  exact ⟨a,a.carrier_eq_graph,(strandEquiv n).left_inv a.mkClass⟩

lemma sort_relabel (x : Ordered n) (p : Perm (Fin n)) : sort (relabel p x) = sort x := by
  obtain ⟨q,hq⟩ := sort_eq_iff.mp (rfl : sort x = sort x)
  exact sort_eq_iff.mpr ⟨q * p, congrArg (fun f : Fin n → ℂ => f ∘ p) hq⟩

def labels (x : Fiber n) : Perm (Fin n) :=
  (sort_eq_iff.mp (show sort x.val = base n from x.property)).choose

lemma relabel_labels (x : Fiber n) : relabel (labels x) (origin n).val = x.val :=
  Subtype.ext (sort_eq_iff.mp (show sort x.val = base n from x.property)).choose_spec.symm

lemma labels_relabel (p : Perm (Fin n)) {x : Fiber n}
    (hx : x.val = relabel p (origin n).val) : labels x = p := by
  have he := (relabel_labels x).trans hx
  exact Equiv.ext fun i => (origin n).val.property (congrFun (congrArg Subtype.val he) i)

def Strands.stack (a b : Strands n) : Strands n where
  endpoint := ⟨relabel (labels a.endpoint) b.endpoint.val,
    (sort_relabel _ _).trans b.endpoint.property⟩
  path := a.path.trans ((b.path.map (continuous_relabel (labels a.endpoint))).cast
    (relabel_labels a.endpoint).symm rfl)

@[simp] theorem Strands.forget_stack (a b : Strands n) :
    (a.stack b).forget = a.forget.trans b.forget := by
  ext1
  funext t
  change sort ((a.path.trans _ ) t) = _
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · exact sort_relabel _ _

theorem Strands.mkClass_stack (a b : Strands n) :
    (a.stack b).mkClass = a.mkClass * b.mkClass := by
  apply (strandMulEquiv n).symm.injective
  rw [map_mul]
  change loop (a.stack b).forget = loop a.forget * loop b.forget
  rw [forget_stack]
  rfl

end
end CatLib.PlaneConfiguration
