/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:38:14 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Comparison

/-! # Transferring generation of a tower by its local operators

Simultaneous expressions define a linear map on a subspace of the first
tower. If the second tower is generated, the trace pairing makes this map
single-valued and it is surjective. Equality of dimensions therefore
forces the subspace to be the full first tower.
-/

@[expose] public section
namespace CatLib.BraidTower
open CategoryTheory MonoidalCategory TensorLink

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    {p : Parameters} {σ : Shape} {X : C} {X' : D} [Simple X] [Simple X']
    {s : LocalRule p X σ} {t : LocalRule p X' σ}

namespace Both

/-- If the target is generated, an upper bound on the dimension of the
source at one level already yields simultaneous expressions there. -/
theorem total_of_finrank_le (a : t.Spans) {n : ℕ}
    (dim : Module.finrank ℂ (tower X n ⟶ tower X n) ≤
      Module.finrank ℂ (tower X' n ⟶ tower X' n))
    (f : tower X n ⟶ tower X n) : ∃ f', Both s t n f f' := by
  have j := joint s t n
  let A : Submodule ℂ (tower X n ⟶ tower X n) :=
    { carrier := {g | ∃ g', Both s t n g g'}
      zero_mem' := ⟨0,by simpa only [zero_smul] using j.smul 0 j.id⟩
      add_mem' := fun ⟨_,v⟩ ⟨_,w⟩ => ⟨_,j.add v w⟩
      smul_mem' := fun c _ ⟨_,v⟩ => ⟨_,j.smul c v⟩ }
  have exists_image (g : A) : ∃ g', Both s t n g.val g' := g.property
  choose image h using exists_image
  let q : A →ₗ[ℂ] (tower X' n ⟶ tower X' n) :=
    { toFun := image
      map_add' := fun g k => unique a (h _) (j.add (h g) (h k))
      map_smul' := fun c g => unique a (h _) (j.smul c (h g)) }
  have sur : Function.Surjective q := by
    intro g'
    obtain ⟨g,v⟩ := total a s n g'
    exact ⟨⟨g,g',v.symm⟩,unique a (h _) v.symm⟩
  have top : A = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm A.finrank_le (dim.trans (LinearMap.finrank_le_finrank_of_surjective sur)))
  change f ∈ A
  rw [top]
  exact Submodule.mem_top

/-- The left member of every simultaneous expression belongs to each closed
family containing the local operators and stable under adding a strand. -/
theorem mem_left {R : ∀ n, (tower X n ⟶ tower X n) → Prop}
    (c : ∀ n, Closed (R n)) (u : ∀ n f, R n f → R (n+1) (f ▷ X))
    (g : ∀ n, R (n+2) (s.g (tower X n))) (e : ∀ n, R (n+2) (s.e (tower X n)))
    {n : ℕ} {f f'} (v : Both s t n f f') : R n f := by
  refine v.induction (R:=fun i a _ => R i a) ?_ (fun _ _ _ a => u _ _ a) g e
  intro i
  exact ⟨(c i).id,fun a b => (c i).comp a b,fun a b => (c i).add a b,
    fun z _ _ a => (c i).smul z a⟩

end Both

/-- Generation transfers from a tower of the same dimensions with the same
local parameters. No braiding is required on either ambient category. -/
theorem LocalRule.spans_of_finrank (a : t.Spans)
    (dim : ∀ n, Module.finrank ℂ (tower X n ⟶ tower X n) =
      Module.finrank ℂ (tower X' n ⟶ tower X' n)) : s.Spans := by
  intro R c u g e n f
  obtain ⟨_,v⟩ := Both.total_of_finrank_le (s := s) a (dim n).le f
  exact v.mem_left c u g e

end CatLib.BraidTower
