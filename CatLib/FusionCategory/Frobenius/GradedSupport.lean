/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:08:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnSupport

/-! # High multidegrees of finite graded modules

The full-content ideal controls the high pieces of any finite module
graded compatibly with the invariant ring. No finiteness hypothesis on
the source of a localized map and no grading of its image are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits BraidCoinvariants
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

variable {I : Type*} [Fintype I] {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)
local notation "R" => InvariantAlgebra Q

/-- A sufficiently high multihomogeneous invariant lies in the prescribed
power of the full-content ideal. -/
theorem high_degree_mem_power (h : ℕ) :
    ∃ q : ℕ, ∀ c : I → ℕ, (∀ i, q ≤ c i) → ∀ r : R, HasInvariantContent F c r →
      r ∈ fullIdeal F ^ h := by
  obtain ⟨q, hq⟩ := high_degree_mem F (𝟙_ C) (fullIdeal F ^ h) h
    (fun r hr m => (fullIdeal F ^ h).mul_mem_right m hr)
  refine ⟨q, ?_⟩
  rintro c hc _ ⟨b, rfl⟩
  exact hq c hc b

/-- A module graded by contents, presented by its additive projections.
Only multiplication by homogeneous invariants has to respect degrees. -/
structure ContentGrading (M : Type*) [AddCommGroup M] [Module R M] where
  project : (I → ℕ) → M →+ M
  finite : ∀ x, ∃ s : Finset (I → ℕ), ∑ c ∈ s, project c x = x
  idempotent : ∀ c x, project c (project c x) = project c x
  orthogonal : ∀ {c d}, c ≠ d → ∀ x, project c (project d x) = 0
  smul : ∀ {c d} {r : R} {x : M}, HasInvariantContent F c r →
    project d x = x → project (c + d) (r • x) = r • x

namespace ContentGrading
variable {F} {M : Type*} [AddCommGroup M] [Module (InvariantAlgebra (⨁ F)) M]
    (g : ContentGrading F M)

/-- Finite generation implies generation by homogeneous elements of
bounded weight, by taking components of generators. -/
theorem bounded_generators [Module.Finite R M] :
    ∃ t : ℕ, Submodule.span R {x | ∃ d, weight d ≤ t ∧ g.project d x = x} = ⊤ := by
  let s := {x | ∃ d, g.project d x = x}
  have h : Submodule.span R s = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := g.finite x
    rw [← ha]
    exact Submodule.sum_mem _ fun d _ => Submodule.subset_span ⟨d, g.idempotent d x⟩
  have fg : (Submodule.span R s).FG := by rw [h]; exact Module.Finite.fg_top
  obtain ⟨u, hu, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp fg
  choose d hd using (fun x : ↥u => show ∃ c, g.project c x.val = x.val from hu x.property)
  refine ⟨Finset.univ.sup (fun x => weight (d x)), top_unique ?_⟩
  rw [← h, eq]
  apply Submodule.span_mono
  intro x hx
  exact ⟨d ⟨x,hx⟩, Finset.le_sup (f := fun y => weight (d y)) (Finset.mem_univ (⟨x,hx⟩ : ↥u)),
    hd ⟨x,hx⟩⟩

private theorem project_scalar {q t : ℕ} {c d : I → ℕ} (P : Submodule R M)
    (high : ∀ i, q + t ≤ c i) (kill : ∀ a, (∀ i, q ≤ a i) → ∀ r : R,
      HasInvariantContent F a r → ∀ x : M, r • x ∈ P)
    (x : M) (hd : weight d ≤ t) (hx : g.project d x = x) (r : R) :
    g.project c (r • x) ∈ P := by
  induction r using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero]; exact P.zero_mem
  | add a b ha hb => rw [add_smul, map_add]; exact P.add_mem ha hb
  | of n f =>
    rw [sum_columns F f, Finset.sum_smul, map_sum]
    apply P.sum_mem
    intro a _
    have hr := hasContent_projector F a.property f
    have hs := g.smul hr hx
    by_cases eq : c = a.val + d
    · subst c
      rw [hs]
      apply kill _ _ _ hr x
      intro i
      have hi : d i ≤ t :=
        (Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd
      have he := high i
      rw [Pi.add_apply] at he
      omega
    · rw [← hs, g.orthogonal eq]
      exact P.zero_mem

/-- The projection to every sufficiently high multidegree lands in
the given submodule if its quotient is killed by a full ideal power. -/
theorem high_degree_mem [Module.Finite R M] (P : Submodule R M)
    (h : ℕ) (kill : ∀ r ∈ fullIdeal F ^ h, ∀ x : M, r • x ∈ P) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ x, g.project c x ∈ P := by
  obtain ⟨q,hq⟩ := high_degree_mem_power F h
  obtain ⟨t,ht⟩ := g.bounded_generators
  refine ⟨q + t, fun c hc x => ?_⟩
  have hx : x ∈ Submodule.span R {y | ∃ d, weight d ≤ t ∧ g.project d y = y} :=
    ht.symm ▸ Submodule.mem_top
  suffices ∀ r : R, g.project c (r • x) ∈ P by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d, hd, e⟩ := hy
    exact g.project_scalar P hc (fun a ha r hr => kill r (hq a ha r hr)) y hd e
  | zero => intro r; rw [smul_zero, map_zero]; exact P.zero_mem
  | add y z _ _ iy iz => intro r; rw [smul_add, map_add]; exact P.add_mem (iy r) (iz r)
  | smul a y _ iy => intro r; rw [← mul_smul]; exact iy _

/-- The high-degree conclusion of the support argument for a map
into a finite graded module. -/
theorem high_degree_mem_range [Module.Finite R M] {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] M)
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ fullIdeal F ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ x, g.project c x ∈ LinearMap.range f := by
  let := jacobson_invariants Q
  let := noetherian_invariants Q
  obtain ⟨h,hh⟩ := Hochschild.exists_power_smul_mem_range f (fullIdeal F) hloc
  exact g.high_degree_mem _ h hh

/-- Direct form for a finite graded cokernel supported on the complement
of the full-color open set. -/
theorem high_degree_zero [Module.Finite R M]
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ fullIdeal F ≤ p →
      Subsingleton (LocalizedModule p.primeCompl M)) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ x, g.project c x = 0 := by
  obtain ⟨b,hb⟩ := g.high_degree_mem_range (0 : M →ₗ[R] M)
    (fun p _ hp y => ⟨0, (hloc p hp).elim _ y⟩)
  exact ⟨b, fun c hc x => by simpa using hb c hc x⟩

/-- A submodule is graded if it contains the components of each element. -/
def Stable (P : Submodule R M) : Prop :=
  ∀ c, ∀ x ∈ P, g.project c x ∈ P

variable (P : Submodule (InvariantAlgebra (⨁ F)) M) (hp : g.Stable P)

/-- The grading on a submodule of cycles. -/
def restrict (hp : g.Stable P) : ContentGrading F P where
  project c :=
    { toFun x := ⟨g.project c x.val, hp c x.val x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ x.val y.val) }
  finite x := by
    obtain ⟨s,hs⟩ := g.finite x.val
    refine ⟨s, Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact hs
  idempotent c x := Subtype.ext (g.idempotent c x.val)
  orthogonal h x := Subtype.ext (g.orthogonal h x.val)
  smul hr hx := Subtype.ext (g.smul hr (congrArg Subtype.val hx))

/-- The component map descending to the quotient by a graded submodule. -/
def quotientProject (hp : g.Stable P) (c : I → ℕ) : M ⧸ P →+ M ⧸ P :=
  QuotientAddGroup.map P.toAddSubgroup P.toAddSubgroup (g.project c)
    (fun x hx => hp c x hx)

@[simp] theorem quotientProject_mk (c : I → ℕ) (x : M) :
    g.quotientProject P hp c (P.mkQ x) = P.mkQ (g.project c x) := rfl

/-- The grading on the homology quotient, or on any quotient by a
graded submodule. -/
def quotient (hp : g.Stable P) : ContentGrading F (M ⧸ P) where
  project := g.quotientProject P hp
  finite y := by
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    obtain ⟨s,hs⟩ := g.finite x
    refine ⟨s, ?_⟩
    simp only [quotientProject_mk, ← map_sum, hs]
  idempotent c y := by
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    simp only [quotientProject_mk, g.idempotent]
  orthogonal h y := by
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    simp only [quotientProject_mk, g.orthogonal h, map_zero]
  smul := by
    intro c d r y hr hy
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    rw [quotientProject_mk] at hy
    rw [← hy, ← map_smul, quotientProject_mk, g.smul hr (g.idempotent d x)]

/-- For a subquotient it is enough to grade the numerator. The
denominator need not be stable if one asks about classes represented
by homogeneous cycles. -/
theorem high_degree_mem_subquotient [Module.Finite R M] (hp : g.Stable P)
    (B : Submodule R P) {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] (P ⧸ B))
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ fullIdeal F ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ x : P,
      g.project c x.val = x.val → B.mkQ x ∈ LinearMap.range f := by
  let := jacobson_invariants Q
  let := noetherian_invariants Q
  obtain ⟨h,hh⟩ := Hochschild.exists_power_smul_mem_range f (fullIdeal F) hloc
  let S := (LinearMap.range f).comap B.mkQ
  have kill (r : R) (hr : r ∈ fullIdeal F ^ h) (x : P) : r • x ∈ S := by
    rw [Submodule.mem_comap, map_smul]
    exact hh _ hr _
  obtain ⟨b,hb⟩ := (g.restrict P hp).high_degree_mem S h kill
  refine ⟨b, fun c hc x hx => ?_⟩
  have he : (g.restrict P hp).project c x = x := Subtype.ext hx
  exact show x ∈ S from he ▸ hb c hc x

end ContentGrading

variable (U : C)
local notation "V" => ColumnModule Q U

theorem projectColumn_absent {n : ℕ} (x : columns Q U n) {c : I → ℕ}
    (hc : c ∉ contents I n) :
    projectColumn F U c (DirectSum.of (columns Q U) n x) = 0 := by
  rw [sum_columns F x, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  exact (hasContent_projector F d.property x).project_zero
    (fun eq => hc (eq ▸ d.property))

theorem projectColumn_hasContent (c : I → ℕ) (x : V) :
    HasContent F c (projectColumn F U c x) := by
  have hz : HasContent F c (0 : V) := ⟨0, by rw [zero_comp, map_zero]⟩
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact hz
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, Preadditive.add_comp, map_add]⟩
  | of n f =>
    by_cases hc : c ∈ contents I n
    · rw [projectColumn_of]
      exact hasContent_projector F hc f
    · rw [projectColumn_absent F U f hc]
      exact hz

theorem finite_projectColumn (x : V) :
    ∃ s : Finset (I → ℕ), ∀ a : Finset (I → ℕ), s ⊆ a →
      ∑ c ∈ a, projectColumn F U c x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun a _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun a h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib,
      hs _ (Finset.union_subset_iff.mp h).1, ht _ (Finset.union_subset_iff.mp h).2]
  | of n f =>
    refine ⟨contents I n, fun a h => ?_⟩
    rw [← Finset.sum_subset h (fun c _ hc => projectColumn_absent F U f hc)]
    simp only [projectColumn_of, ← map_sum, ← Preadditive.comp_sum, sum_projector, Category.comp_id]

/-- The multigrading on the actual columns, inherited from the
color idempotents of the braid coinvariants. -/
def columnGrading : ContentGrading F V where
  project := projectColumn F U
  finite x := by
    obtain ⟨s,hs⟩ := finite_projectColumn F U x
    exact ⟨s, hs s (Finset.Subset.refl s)⟩
  idempotent c x := (projectColumn_hasContent F U c x).project
  orthogonal h x := (projectColumn_hasContent F U _ x).project_zero h.symm
  smul := by
    intro c d r x hr hx
    have hd := projectColumn_hasContent F U d x
    rw [hx] at hd
    exact (hr.smul hd).project

/-- The localized surjectivity test applied to any subquotient of
columns, with classes represented by homogeneous cycles. -/
theorem high_degree_mem_column_subquotient (Z : Submodule R V)
    (hz : ∀ c, ∀ x ∈ Z, projectColumn F U c x ∈ Z)
    (B : Submodule R Z) {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] (Z ⧸ B))
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ fullIdeal F ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ b : U ⟶ grade F c,
      ∀ hb : DirectSum.of (columns Q U) (weight c) (b ≫ includeGrade F c) ∈ Z,
      B.mkQ ⟨_, hb⟩ ∈ LinearMap.range f := by
  let := finite_columns_complex Q U
  obtain ⟨n,hn⟩ := (columnGrading F U).high_degree_mem_subquotient Z hz B f hloc
  refine ⟨n, fun c hc b hb => hn c hc ⟨_,hb⟩ ?_⟩
  exact (show HasContent F c
    (DirectSum.of (columns Q U) (weight c) (b ≫ includeGrade F c)) from ⟨b,rfl⟩).project

end CatLib.Frobenius.ColoredBraid
