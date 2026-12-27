/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:03:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Periodic
public import CatLib.LinearAlgebra.GradedChain

/-! # Noetherian induction along a periodic splice

In a two-step exact sequence the two middle objects need not be projective.
It suffices to know the graded ascending chain condition for their Ext groups.
The two long exact sequences then give this condition modulo the period,
and induction on degree lifts it to the whole graded module.
-/

@[expose] public section
noncomputable section
namespace CatLib.YonedaAlgebra
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits GradedChain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [HasExt C]
    [Linear k C] {M : C} {ι : Type*} (u : ι → Ext M M 2)

/-- Degree-two operators on the graded Ext spaces, acting at the target. -/
def operators (X : C) (i : ι) (n : ℕ) : Ext X M n →ₗ[k] Ext X M (n+2) :=
  (u i).postcompOfLinear k X rfl

variable {k u} {X P K : C}

private theorem restrict_step (p : P ⟶ X)
    (a : Acc (operators k u P)) (S : ℕ → ∀ n, Submodule k (Ext X M n))
    (mono : Monotone S) (st : ∀ m, Stable (operators k u X) (S m)) :
    ∃ m, ∀ l n x, x ∈ S l n → ∃ y ∈ S m n, (Ext.mk₀ p).comp (x-y) (zero_add n) = 0 := by
  let f n : Ext X M n →ₗ[k] Ext P M n := (Ext.mk₀ p).precompOfLinear k M (zero_add n)
  let A l n := (S l n).map (f n)
  have monoA : Monotone A := fun _ _ e n => Submodule.map_mono (mono e n)
  have stA (l) : Stable (operators k u P) (A l) := by
    rintro i n _ ⟨x, hx, rfl⟩
    refine ⟨_, st l i n x hx, ?_⟩
    exact (Ext.comp_assoc (Ext.mk₀ p) x (u i) (zero_add n) rfl
      (show 0 + n + 2 = n + 2 by omega)).symm
  obtain ⟨m, hm⟩ := a A monoA stA
  refine ⟨m, fun l n x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := hm l n (Submodule.mem_map_of_mem hx)
  refine ⟨y,hy,?_⟩
  change f n (x - y) = _
  rw [map_sub,e,sub_self]

/-- Transport the chain condition by a retract in the source. -/
theorem acc_of_retract (p : P ⟶ X) (i : X ⟶ P) (hi : i ≫ p = 𝟙 X)
    (a : Acc (operators k u P)) : Acc (operators k u X) := by
  intro S mono st
  obtain ⟨m,hm⟩ := restrict_step p a S mono st
  refine ⟨m, fun l n x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := hm l n x hx
  have z := congrArg (fun f : Ext P M n => (Ext.mk₀ i).comp f (zero_add n)) e
  rw [Ext.mk₀_comp_mk₀_assoc, hi, Ext.mk₀_id_comp, Ext.comp_zero] at z
  exact (sub_eq_zero.mp z).symm ▸ hy

private theorem restrict_zero {p : P ⟶ X} {q : K ⟶ P} {w : q ≫ p = 0}
    (s : (ShortComplex.mk q p w).ShortExact)
    {x : Ext X M 0} (h : (Ext.mk₀ p).comp x (zero_add 0) = 0) : x = 0 := by
  let : Epi p := s.epi_g
  exact (Ext.precomp_mk₀_injective_of_epi M p) (h.trans (map_zero _).symm)

private theorem acc_modulo_period (s : TwoStep X) (b : ι)
    (act : ∀ n (x : Ext X M n), s.period.comp x (add_comm 2 n) = x.comp (u b) rfl)
    (a : Acc (operators k u s.P)) (c : Acc (operators k u s.Q))
    (S : ℕ → ∀ n, Submodule k (Ext X M n)) (mono : Monotone S)
    (st : ∀ m, Stable (operators k u X) (S m)) :
    ∃ m, ∀ l n x, x ∈ S l n → ∃ y ∈ S m n, Image (operators k u X b) n (x - y) := by
  let d n : Ext s.K M n →ₗ[k] Ext X M (n+1) :=
    s.first.extClass.precompOfLinear k M (add_comm 1 n)
  let A l n := (S l (n+1)).comap (d n)
  have monoA : Monotone A := fun _ _ e n => Submodule.comap_mono (mono e _)
  have stA (l) : Stable (operators k u s.K) (A l) := by
    intro i n x hx
    have h := st l i (n+1) (d n x) hx
    change (s.first.extClass.comp x (add_comm 1 n)).comp (u i) rfl ∈ _ at h
    rw [Ext.comp_assoc _ _ _ (add_comm 1 n) rfl (show 1 + n + 2 = n + 1 + 2 by omega)] at h
    exact h
  obtain ⟨m,hm⟩ := restrict_step s.p a S mono st
  obtain ⟨r,hr⟩ := restrict_step s.q c A monoA stA
  refine ⟨max m r, fun l n x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := hm l n x hx
  have hy' := mono (le_max_left m r) n hy
  cases n with
  | zero => exact ⟨y,hy',restrict_zero s.first e⟩
  | succ n =>
    obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ s.first M _ e (add_comm 1 n)
    have eq : d n z = x-y := hz
    have hz' : z ∈ A (max l m) n := by
      change d n z ∈ S (max l m) (n+1)
      rw [eq]
      exact Submodule.sub_mem _ (mono (le_max_left _ _) _ hx) (mono (le_max_right _ _) _ hy)
    obtain ⟨w,hw,ew⟩ := hr _ _ _ hz'
    refine ⟨y + d n w, Submodule.add_mem _ hy' (mono (le_max_right _ _) _ hw), ?_⟩
    rw [← sub_sub, ← eq, ← map_sub]
    cases n with
    | zero => rw [restrict_zero s.second ew, map_zero]; rfl
    | succ n =>
      obtain ⟨t,ht⟩ := Ext.contravariant_sequence_exact₃ s.second M _ ew (add_comm 1 n)
      refine ⟨t, ?_⟩
      change t.comp (u b) rfl = s.first.extClass.comp (z - w) (add_comm 1 (n+1))
      rw [← act, TwoStep.period, Ext.comp_assoc _ _ _ rfl (add_comm 1 n)
        (show 1 + 1 + n = n + 2 by omega),ht]

/-- The period acts by one of the specified operators. -/
theorem TwoStep.acc (s : TwoStep X) (b : ι)
    (act : ∀ n (x : Ext X M n), s.period.comp x (add_comm 2 n) = x.comp (u b) rfl)
    (a : Acc (operators k u s.P)) (c : Acc (operators k u s.Q)) :
    Acc (operators k u X) := by
  refine acc_of_image b ?_ (acc_modulo_period s b act a c)
  intro i n x
  change (x.comp (u i) rfl).comp (u b) rfl = (x.comp (u b) rfl).comp (u i) rfl
  rw [← act, ← act, Ext.comp_assoc _ _ _ (add_comm 2 n) rfl
    (show 2+n+2 = n+2+2 by omega)]

/-- Projective objects start the induction, since only degree zero can survive. -/
theorem acc_of_projective [Projective X] [FiniteDimensional k (X ⟶ M)] :
    Acc (operators k u X) := by
  let : FiniteDimensional k (Ext X M 0) := Module.Finite.equiv Ext.linearEquiv₀.symm
  intro S mono _
  let A : ℕ →o Submodule k (Ext X M 0) := ⟨fun l => S l 0, fun _ _ e => mono e 0⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance A
  refine ⟨m, fun l n x hx => ?_⟩
  cases n with
  | zero =>
    rcases le_total l m with e | e
    · exact mono e _ hx
    · exact (hm l e).symm.le hx
  | succ n => rw [x.eq_zero_of_projective]; exact Submodule.zero_mem _

/-- The Yoneda multiplication formula with an arbitrary name for the degree. -/
theorem of_comp {i j n : ℕ} (a : Ext M M i) (b : Ext M M j) (h : i+j = n) :
    of n (a.comp b h) = of j b * of i a := by
  rw [of_mul_of]
  have aux (l : ℕ) (q : i+j = l) : of n (a.comp b h) = of l (a.comp b q) := by
    subst n
    subst l
    rfl
  exact aux _ _

/-- The ascending chain condition produces finitely many generators under
linear combinations and left multiplication by the specified classes. -/
theorem generators_of_acc (h : Acc (operators k u M)) :
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ U : Submodule k (YonedaAlgebra M),
      (∀ i, g i ∈ U) → (∀ i x, x ∈ U → of 2 (u i) * x ∈ U) → ∀ x, x ∈ U := by
  classical
  let good (s : Finset (YonedaAlgebra M)) (U : Submodule k (YonedaAlgebra M)) :=
    (∀ g ∈ s, g ∈ U) ∧ ∀ i x, x ∈ U → of 2 (u i) * x ∈ U
  let S (s : Finset (YonedaAlgebra M)) (n : ℕ) : Submodule k (Ext M M n) := {
    carrier := {x | ∀ U, good s U → of n x ∈ U}
    zero_mem' := fun U _ => by rw [map_zero]; exact U.zero_mem
    add_mem' := fun hx hy U p => by rw [map_add]; exact U.add_mem (hx U p) (hy U p)
    smul_mem' := fun c x hx U p => by rw [of_smul]; exact U.smul_mem c (hx U p) }
  have mono : Monotone S := by
    intro s t e n x hx U p
    exact hx U ⟨fun g hg => p.1 g (e hg), p.2⟩
  have st (s) : Stable (operators k u M) (S s) := by
    intro i n x hx U p
    change of (n+2) (x.comp (u i) rfl) ∈ U
    rw [of_comp]
    exact p.2 i _ (hx U p)
  have cover (n) (x : Ext M M n) : ∃ s, x ∈ S s n :=
    ⟨{of n x}, fun _ p => p.1 _ (Finset.mem_singleton_self _)⟩
  obtain ⟨s, full⟩ := h.finite_support S mono st cover
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (e i).val, fun U gen step x => ?_⟩
  have g : good s U := by
    refine ⟨fun y hy => ?_, step⟩
    simpa only [Equiv.apply_symm_apply] using gen (e.symm ⟨y,hy⟩)
  exact YonedaAlgebra.induction_on (P := fun y => y ∈ U) x U.zero_mem
    (fun n y => full n y U g) (fun _ _ => U.add_mem)

/-- Only finitely many period classes are needed to generate the algebra. -/
theorem finiteType_of_acc [Finite ι] (h : Acc (operators k u M)) :
    Algebra.FiniteType k (YonedaAlgebra M) := by
  obtain ⟨n,g,gen⟩ := generators_of_acc h
  let A := Algebra.adjoin k (Set.range g ∪ Set.range (fun i => of 2 (u i)))
  refine ⟨Subalgebra.fg_def.mpr ⟨_, (Set.finite_range g).union
    (Set.finite_range (fun i => of 2 (u i))), top_unique fun x _ => gen A.toSubmodule ?_ ?_ x⟩⟩
  · exact fun i => Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))
  · exact fun i y hy => A.mul_mem (Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))) hy

end CatLib.YonedaAlgebra
