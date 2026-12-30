/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:41 +08:00
-/
module

public import CatLib.Models.SlTwo.Pieri
public import CatLib.CategoryTheory.Semisimple.SchurEquivalence
public import CatLib.Models.SlTwo.BracketParameter
public import CatLib.Models.SlTwo.Walk
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Frobenius.ActionTower

/-! # Tensor powers of a type A₁ Pieri generator

Each walk from the unit to weight `i` has length at least `i` and the
same parity as `i`. The shortest walk is unique. These facts give the
support, multiplicity and vanishing conditions for tensor recognition.
-/

@[expose] public section
namespace CatLib.SlTwo.Pieri
open CategoryTheory MonoidalCategory ActionLink
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {k : ℕ}
    {d : SchurGenerators ℂ (Weight k) C} {V : C} {hk : 0 < k} (r : Pieri d V hk)

include r

theorem simple : Simple V := by
  let := d.simple_obj ⟨1,by omega⟩
  exact Simple.of_iso r.one.some.symm

/-- The ordinary fusion table in the numbering supplied by the Schur family. -/
theorem categoryTable_eq : categoryTable ℂ d.simpleClassEquiv = table k := by
  funext a b c
  exact (Linear.homCongr ℂ (d.simpleClassRepIso c)
    (tensorIso (d.simpleClassRepIso a) (d.simpleClassRepIso b))).finrank_eq.trans (r.multiplicity a b c)

theorem line_fpDim (a : Weight k) : fusionFPDim ℂ (d.obj a) = qdim k a := by
  rw [← fusionFPDim_iso ℂ (d.simpleClassRepIso a), ← categoryTable_fpDim ℂ d.simpleClassEquiv,
    r.categoryTable_eq, fpDim_eq]

theorem dim : fusionFPDim ℂ V = 2 * Real.cos (Real.pi / (k+2 : ℕ)) := by
  rw [← fusionFPDim_iso ℂ r.one.some, r.line_fpDim, qdim_eq_div_sin]
  have nz : Real.sin (Real.pi / (k+2 : ℝ)) ≠ 0 := by
    have h := qdim_pos k 0
    rw [qdim_eq_div_sin] at h
    intro z
    simp [z] at h
  push_cast
  rw [show Real.pi * (1+1) / (k+2 : ℝ) = 2 * (Real.pi / (k+2 : ℝ)) by ring,
    Real.sin_two_mul,div_eq_iff nz]
  ring

theorem support (n : ℕ) (i : Weight k) :
    (0 < Module.finrank ℂ ((d.simpleClassEquiv i).rep ⟶ level V n) ↔
      i.val ≤ n ∧ i.val % 2 = n % 2) ∧
    (i.val = n → Module.finrank ℂ ((d.simpleClassEquiv i).rep ⟶ level V n) = 1) := by
  let : Fintype (SimpleClass C) := Fintype.ofEquiv _ d.simpleClassEquiv
  let b : Weight k := ⟨1,by omega⟩
  refine walk_count (table k b) (fun m l => l.val ≤ m ∧ l.val % 2 = m % 2)
    (fun m l => l.val = m) ?_ ?_ (fun h e => Fin.ext (h.trans e.symm))
    (fun m l => Module.finrank ℂ ((d.simpleClassEquiv l).rep ⟶ level V m)) ?_ ?_
    (fun h => ⟨h.le,congrArg (· % 2) h⟩) n i
  · intro m j h
    by_cases z : j.val = 0
    · refine ⟨b,by unfold b; dsimp; omega,?_⟩
      rw [fundamental_rule hk]; simp [b,z]
    · refine ⟨⟨j.val-1,by omega⟩,by dsimp; omega,?_⟩
      rw [fundamental_rule hk]; dsimp; split_ifs <;> omega
  · intro m l j h r
    rw [fundamental_rule hk] at r
    split_ifs at r <;> omega
  · intro j
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    rw [show level V 0 = 𝟙_ C from rfl,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
    have eq : SimpleClass.of (𝟙_ C) = d.simpleClassEquiv 0 := by
      exact (SimpleClass.of_eq_iff.mpr ⟨r.zero.some.symm ≪≫ (d.simpleClassRepIso 0).symm⟩).trans
        (SimpleClass.of_rep _)
    rw [eq]
    simp only [Equiv.apply_eq_iff_eq,Fin.ext_iff,Fin.val_zero]
    split <;> omega
  · intro m j
    change Module.finrank ℂ ((d.simpleClassEquiv j).rep ⟶ (tensorLeft V).obj (level V m)) = _
    rw [hom_finrank_map_eq_sum_simples,← Equiv.sum_comp d.simpleClassEquiv]
    refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
    exact (Linear.homCongr ℂ (d.simpleClassRepIso j)
      (tensorIso r.one.some.symm (d.simpleClassRepIso l))).finrank_eq.trans
        (r.multiplicity b l j)

theorem apart (n : ℕ) (f : level V n ⟶ level V (n+1)) : f = 0 := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k:=ℂ) _)
  intro i g
  obtain ⟨j,rfl⟩ := d.simpleClassEquiv.surjective i
  rw [Limits.comp_zero]
  change g ≫ f = 0
  by_contra nf
  have h := (r.support n j).1.mp
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g,fun h => nf (by rw [h,Limits.zero_comp])⟩)
  have l := (r.support (n+1) j).1.mp
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g ≫ f,nf⟩)
  omega

theorem cover (i : SimpleClass C) : ∃ n, Nonempty (Retract i.rep (level V n)) := by
  obtain ⟨j,rfl⟩ := d.simpleClassEquiv.surjective i
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    ((r.support j.val j).1.mpr ⟨le_rfl,rfl⟩)
  obtain ⟨g,hg⟩ := (IsMultifusionCategory.semisimple (k := ℂ) _).simple_map_retract hf
  exact ⟨j.val,⟨⟨f,g,hg⟩⟩⟩

theorem generator : IsTensorGenerator V := by
  apply top_unique
  intro X _ P hp _ hx
  apply (hp.iff_support ℂ X).mpr
  intro i _
  obtain ⟨n,⟨u⟩⟩ := r.cover i
  apply hp.of_mono u.i
  clear u
  induction n with
  | zero => exact hp.unit
  | succ n ih => exact hp.tensor (hx _ rfl) ih

end

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] {k : ℕ}
    {d : SchurGenerators ℂ (Weight k) C} {V : C} {hk : 0 < k} (r : Pieri d V hk)

include r

theorem oneNew (n : ℕ) : TensorLink.OneNew ℂ (level V (n+2)) (level V n) := by
  let i : Weight k := ⟨min k (n+2),by omega⟩
  refine ⟨d.simpleClassEquiv i, fun j => ?_⟩
  obtain ⟨l,rfl⟩ := d.simpleClassEquiv.surjective j
  rw [(r.support _ _).1,(r.support n _).1]
  intro h
  by_cases a : l.val ≤ n
  · exact Or.inl ⟨a,by omega⟩
  exact Or.inr ⟨congrArg d.simpleClassEquiv (Fin.ext (by unfold i; dsimp; omega)),
    (r.support _ _).2 (by omega)⟩

end CatLib.SlTwo.Pieri
