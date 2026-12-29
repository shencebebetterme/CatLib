/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:31:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reconstruction
public import CatLib.TensorCategory.Module.OrbitEnd

/-! # A generator with one simple in each action orbit

Over a finite multitensor category an exact module need not be indecomposable.
Selecting one simple from each action orbit gives a generator whose internal
endomorphisms still form a quotient of the algebra of natural operations.
Annihilators of the selected simples determine the kernel of this quotient.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65) for the use of an orbit transversal.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts actionLeft_preservesFiniteColimits additiveRight
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C M N : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    {R : Mon C} (a : NaturalAction R M) (b : NaturalAction R N)
    {ι : Type*} [Fintype ι] (s : ι → SimpleClass M) (t : ι → SimpleClass N)

local notation "m" => (SimpleClass.rep ∘ s)
local notation "n" => (SimpleClass.rep ∘ t)

include k in
/-- A sum of simples meeting every orbit generates the module. -/
theorem generates_of_meets (ex : IsExactModuleAction C M)
    (hs : ∀ j : SimpleClass M, ∃ i, ActionReachable C (s i) j) (X : M) :
    ∃ (V : C) (p : V ⊙ₗ (⨁ m) ⟶ X), Epi p := by
  apply (generator_iff_composition_factors k ex _).mpr _ X
  intro j
  obtain ⟨i,V,S,f,p,mono,epi⟩ := hs j
  refine ⟨V,S,f ≫ (actionLeft M V).map (biproduct.ι m i),p,?_,epi⟩
  let := (actionLeft_exact (M := M) V).1
  infer_instance

namespace NaturalAction

omit [LinearModuleCategory C M k] [Linear k M] in
/-- Restriction to a biproduct amounts to restriction to every summand. -/
theorem eval_sum_eq_zero_iff {V : C} (f : V ⟶ R.X) :
    a.eval f (⨁ m) = 0 ↔ ∀ i, a.eval f (s i).rep = 0 := by
  constructor
  · intro h i
    apply (cancel_mono (biproduct.ι m i)).mp
    erw [← a.natural, h, comp_zero, zero_comp]
  · intro h
    refine biproduct.hom_ext _ _ fun i => ?_
    erw [← a.natural, h, comp_zero, zero_comp]

omit [LinearModuleCategory C M k] [Linear k M] [LinearModuleCategory C N k] [Linear k N] in
theorem below_sum (h : ∀ i, a.Below b (s i).rep (t i).rep) :
    a.Below b (⨁ m) (⨁ n) := by
  intro V f u
  exact (b.eval_sum_eq_zero_iff t f).mpr fun i =>
    h i V f ((a.eval_sum_eq_zero_iff s f).mp u i)

omit [LinearModuleCategory C M k] [Linear k M] in
/-- There are no off-diagonal matrix entries between distinct orbits,
even after translating by an arbitrary object of the acting category. -/
theorem toEnd_epi_sum (d : a.Interpolates)
    (sep : ∀ i j, ActionReachable C (s i) (s j) → i = j)
    {X : C} (h : ModuleInternalHom C (⨁ m) (⨁ m) X) : Epi (a.toEnd h).hom := by
  obtain ⟨P⟩ := EnoughProjectives.presentation X
  let F := actionLeft M P.p
  let g := h.homEquiv P.f
  let z (i : ι) := F.map (biproduct.ι m i) ≫ g ≫ biproduct.π m i
  let u : ∀ j : SimpleClass M, P.p ⊙ₗ j.rep ⟶ j.rep :=
    fun j => ∑ i, Function.update (fun l : SimpleClass M => (0 : P.p ⊙ₗ l.rep ⟶ l.rep))
      (s i) (z i) j
  obtain ⟨f,hf⟩ := d P.p u
  have diag (i : ι) : a.eval f (s i).rep = z i := by
    rw [hf]
    unfold u
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Function.update_self]
    intro j _ ne
    apply Function.update_of_ne
    intro e
    exact ne (sep j i (by rw [e]; exact ActionReachable.refl _))
  suffices f ≫ (a.toEnd h).hom = P.f from epi_of_epi_fac this
  apply h.homEquiv.injective
  rw [a.toEnd_eval]
  have entry (i : ι) : F.map (biproduct.ι m i) ≫ a.eval f (⨁ m) =
      F.map (biproduct.ι m i) ≫ g := by
    refine biproduct.hom_ext _ _ fun j => ?_
    have e := a.natural f (biproduct.ι m i)
    change F.map _ ≫ _ = _ at e
    rw [e, assoc, assoc]
    by_cases eq : i = j
    · subst j
      erw [biproduct.ι_π_self, comp_id, diag]
    rw [biproduct.ι_π_ne _ eq, comp_zero]
    by_contra nz
    let : Simple (m j) := inferInstanceAs (Simple (s j).rep)
    let := epi_of_nonzero_to_simple (Ne.symm nz)
    exact eq (sep i j (ActionReachable.of_epi
      (F.map (biproduct.ι m i) ≫ g ≫ biproduct.π m j)))
  exact (isColimitOfPreserves F (biproduct.isColimit m)).hom_ext fun i => entry i.as


variable [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]

/-- Matched annihilators give a bijection of simples. -/
theorem exists_matching (x : a.DetectsZero) (y : b.DetectsZero)
    (d : a.Interpolates) (e : b.Interpolates) :
    ∃ r : SimpleClass M ≃ SimpleClass N, ∀ j,
      a.Below b j.rep (r j).rep ∧ b.Below a (r j).rep j.rep := by
  choose r hr hs using b.match_simple a y x d
  choose p hp hq using a.match_simple b x y e
  refine ⟨⟨r,p,?_,?_⟩, fun j => ⟨hs j,hr j⟩⟩
  · exact fun j => a.eq_of_below d fun T f z => hr j T f (hp (r j) T f z)
  · exact fun j => b.eq_of_below e fun T f z => hp j T f (hr (p j) T f z)

omit [FiniteAbelianCategory k N] in
/-- If the matching of annihilators respects action orbits, a single
quotient algebra reconstructs the two module categories. -/
theorem reconstruct_of_orbits (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (d : a.Interpolates) (e : b.Interpolates) (r : SimpleClass M ≃ SimpleClass N)
    (w : ∀ j, a.Below b j.rep (r j).rep ∧ b.Below a (r j).rep j.rep)
    (p : ∀ i j, ActionReachable C i j ↔ ActionReachable C (r i) (r j)) :
    Nonempty (ModuleEquivalence C M N) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (ActionOrbit k ex)
  let u : ActionOrbit k ex → SimpleClass M := Quotient.out
  let v := r ∘ u
  have sep : ∀ i j, ActionReachable C (u i) (u j) → i = j := by
    intro i j h
    exact i.out_eq.symm.trans ((Quotient.sound h).trans j.out_eq)
  have meet : ∀ j, ∃ i, ActionReachable C (u i) j := fun j =>
    ⟨Quotient.mk _ j,Quotient.exact (Quotient.out_eq (Quotient.mk (actionOrbitSetoid k ex) j))⟩
  have meet' : ∀ j, ∃ i, ActionReachable C (v i) j := by
    intro j
    obtain ⟨l,rfl⟩ := r.surjective j
    obtain ⟨i,h⟩ := meet l
    exact ⟨i,(p _ _).mp h⟩
  let X := ⨁ (SimpleClass.rep ∘ u)
  let Y := ⨁ (SimpleClass.rep ∘ v)
  choose H h using fun z : M => exists_rep (C := C) k X z
  choose K g using fun z : N => exists_rep (C := C) k Y z
  let U := fun z => (h z).some
  let V := fun z => (g z).some
  let := a.toEnd_epi_sum u d sep (U X)
  let := b.toEnd_epi_sum v e (fun i j q => sep i j ((p _ _).mpr q)) (V Y)
  have s₁ : a.Below b X Y := a.below_sum b u v fun i => (w (u i)).1
  have s₂ : b.Below a Y X := b.below_sum a v u fun i => (w (u i)).2
  obtain ⟨iso⟩ := iso_of_equal_kernels (k := k) (a.toEnd (U X)) (b.toEnd (V Y))
    (a.kernel_le b s₁ _ _) (b.kernel_le a s₂ _ _)
  let := preservesFiniteColimits_of_exactAction U ex
  let := preservesFiniteColimits_of_exactAction V ey
  let A := reconstructionOfGenerator U (generates_of_meets u ex meet)
  let B := reconstructionOfGenerator V (generates_of_meets v ey meet')
  exact ⟨(A.trans (TwoCategory.rightModulesEquivalence iso)).trans B.inverse⟩

end NaturalAction
end CatLib.ActionEnd
