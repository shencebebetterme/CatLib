/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Coxeter/ArtinTits.
-/
module

public import CatLib.BraidGroup.Coxeter

@[expose] public section

namespace CatLib.ArtinBraid
variable {B : Type*} {M : CoxeterMatrix B}

/-- A family satisfying the alternating braid relations of M gives an
action of its Artin group. -/
def liftOfCoxeter {G : Type*} [Group G] (f : B → G)
    (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod) : OfCoxeter M →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨i,j,rfl⟩
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def,
      FreeGroup.lift_apply_of, hf i j, map_inv, mul_inv_cancel])

@[simp] theorem liftOfCoxeter_simple {G : Type*} [Group G] (f : B → G) (hf) (i : B) :
    liftOfCoxeter f hf (simple M i) = f i := PresentedGroup.toGroup.of _

/-- Generators joined in the commutation graph commute in its presentation. -/
theorem commute_of_entry_two {i j : B} (h : M i j = 2) :
    Commute (PresentedGroup.of i : CommutingPresentation M) (PresentedGroup.of j) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (x := FreeGroup.of i * FreeGroup.of j)
    (y := FreeGroup.of j * FreeGroup.of i) ⟨i,j,h,rfl⟩

end CatLib.ArtinBraid
