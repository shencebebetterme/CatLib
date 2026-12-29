/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.DrinfeldJimbo
public import CatLib.HopfAlgebra.Quantum.DividedPowerRelations

/-!
# Specializing highest-weight modules at generic parameters

Compare Verma modules at the indeterminate and at the chosen parameter.
Words in the lowering generators pair their vectors over rational functions
regular at the parameter. Their vacuum coefficients specialize. A relation
in the integral form therefore acts into the maximal submodule, even when
the chosen parameter is algebraic over the prime field.
-/

noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k]

/-- Evaluation on fractions whose denominator survives specialization. -/
private def AtParam (q : kˣ) (a : Frac) (b : k) : Prop :=
  ∃ c d : Coeff, eval q d ≠ 0 ∧
    a * algebraMap Coeff Frac d = algebraMap Coeff Frac c ∧ b * eval q d = eval q c

namespace AtParam
variable {q : kˣ} {a a' : Frac} {b b' : k}

private theorem of_coeff (q : kˣ) (c : Coeff) :
    AtParam q (algebraMap Coeff Frac c) (eval q c) :=
  ⟨c, 1, by simp⟩

private theorem zero : AtParam q 0 0 := by simpa using of_coeff q 0

private theorem one : AtParam q 1 1 := by simpa using of_coeff q 1

private theorem neg_one : AtParam q (-1) (-1) := by simpa using of_coeff q (-1)

private theorem zero_right (h : AtParam q 0 b) : b = 0 := by
  obtain ⟨c,d,hd,hc,hb⟩ := h
  rw [zero_mul, ← map_zero (algebraMap Coeff Frac)] at hc
  rw [← IsFractionRing.injective Coeff Frac hc, map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right hd

private theorem add (h : AtParam q a b) (h' : AtParam q a' b') : AtParam q (a+a') (b+b') := by
  obtain ⟨c,d,hd,hc,hb⟩ := h
  obtain ⟨e,f,hf,he,hb'⟩ := h'
  refine ⟨c*f+e*d, d*f, by rw [map_mul]; exact mul_ne_zero hd hf, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← hc, ← he]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, ← hb, ← hb']
    ring

private theorem mul (h : AtParam q a b) (h' : AtParam q a' b') : AtParam q (a*a') (b*b') := by
  obtain ⟨c,d,hd,hc,hb⟩ := h
  obtain ⟨e,f,hf,he,hb'⟩ := h'
  refine ⟨c*e, d*f, by rw [map_mul]; exact mul_ne_zero hd hf, ?_, ?_⟩
  · rw [map_mul, map_mul, mul_mul_mul_comm, hc, he]
  · rw [map_mul, map_mul, mul_mul_mul_comm, hb, hb']

private theorem inv (h : AtParam q a b) (hb : b ≠ 0) : AtParam q a⁻¹ b⁻¹ := by
  obtain ⟨c,d,hd,hc,hb'⟩ := h
  have hn : eval q c ≠ 0 := hb' ▸ mul_ne_zero hb hd
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, ← map_zero (algebraMap Coeff Frac)] at hc
    exact hn (by rw [← IsFractionRing.injective Coeff Frac hc, map_zero])
  exact ⟨d,c,hn, by rw [← hc, inv_mul_cancel_left₀ ha], by rw [← hb', inv_mul_cancel_left₀ hb]⟩

private theorem weight_at (q : kˣ) (z : ℤ) : AtParam q (weight v z) (weight q z) := by
  rw [← generic_weight, ← eval_weight]
  exact of_coeff _ _

variable (D : Datum k ι)

private theorem coeff (i : ι) : AtParam D.q ((generic D).coeff i) (D.coeff i) := by
  apply inv _ (sub_ne_zero.mpr (D.admissible i))
  have h := weight_at D.q (D.d i)
  simp only [weight, zpow_natCast] at h
  simpa only [neg_one_mul, ← sub_eq_add_neg] using!
    h.add (neg_one.mul (h.inv (Units.ne_zero _)))

private theorem factorial (i : ι) (n : ℕ) :
    AtParam D.q (quantumFactorial ((generic D).param i) n) (quantumFactorial (D.param i) n) := by
  induction n with
  | zero => simpa using one (q := D.q)
  | succ n ih =>
    rw [quantumFactorial_succ, quantumFactorial_succ, ← choose_one, ← choose_one]
    apply ih.mul
    simpa only [map_gaussian _ v generic_weight, map_gaussian _ _ (eval_weight _)] using!
      of_coeff D.q (gaussian (D.d i) (n+1) 1)

end AtParam

variable {D : Datum k ι} {x : ι → ℤ}

/-- Paired lowering words and their combinations with matching coefficients. -/
private inductive Paired (D : Datum k ι) (x : ι → ℤ) :
    VermaModule (generic D).rootLattice ((generic D).weight x) →
    VermaModule D.rootLattice (D.weight x) → Prop
  | vac : Paired D x (vermaVac (generic D).rootLattice ((generic D).weight x))
      (vermaVac D.rootLattice (D.weight x))
  | add {p q m n} : Paired D x p m → Paired D x q n → Paired D x (p+q) (m+n)
  | scale {p m a b} : AtParam D.q a b → Paired D x p m → Paired D x (a • p) (b • m)
  | lower (i : ι) {p m} : Paired D x p m →
      Paired D x ((generic D).rootLattice.lowering i • p) (D.rootLattice.lowering i • m)

namespace Paired

variable {p q : VermaModule (generic D).rootLattice ((generic D).weight x)}
  {m n : VermaModule D.rootLattice (D.weight x)}

private theorem zero : Paired D x 0 0 := by
  simpa using scale AtParam.zero (vac (D := D) (x := x))

private theorem sub (h : Paired D x p m) (h' : Paired D x q n) :
    Paired D x (p-q) (m-n) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (scale AtParam.neg_one h')

private theorem toral (h : Paired D x p m) (μ : ι →₀ ℤ) :
    Paired D x ((generic D).rootLattice.toral μ • p) (D.rootLattice.toral μ • m) := by
  induction h with
  | vac =>
    rw [K_smul_vermaVac, K_smul_vermaVac]
    exact scale (AtParam.weight_at D.q (D.weight x μ)) vac
  | add _ _ ih jh =>
    rw [smul_add, smul_add]
    exact ih.add jh
  | scale ha _ ih =>
    rw [smul_comm, smul_comm (D.rootLattice.toral μ)]
    exact scale ha ih
  | lower i _ ih =>
    rw [← mul_smul, ← mul_smul, LatticeDatum.lowering, LatticeDatum.lowering,
      LatticeDatum.toral_mul_F, LatticeDatum.toral_mul_F, smul_assoc, smul_assoc,
      mul_smul, mul_smul]
    exact scale ((AtParam.weight_at D.q (D.rootLattice.pairing i μ)).inv
      (Units.ne_zero _)) (lower i ih)

private theorem raise (h : Paired D x p m) (i : ι) :
    Paired D x ((generic D).rootLattice.raising i • p) (D.rootLattice.raising i • m) := by
  induction h with
  | vac =>
    rw [E_smul_vermaVac, E_smul_vermaVac]
    exact zero
  | add _ _ ih jh =>
    rw [smul_add, smul_add]
    exact ih.add jh
  | scale ha _ ih =>
    rw [smul_comm, smul_comm (D.rootLattice.raising i)]
    exact scale ha ih
  | lower j h ih =>
    rw [← mul_smul, ← mul_smul]
    by_cases hij : i = j
    · subst j
      rw [(generic D).rootLattice.isRep_generators.e_f, D.rootLattice.isRep_generators.e_f,
        add_smul, add_smul, mul_smul, mul_smul, smul_assoc, smul_assoc, sub_smul, sub_smul]
      exact (lower i ih).add (scale (AtParam.coeff D i)
        ((h.toral (D.rootLattice.root i)).sub (h.toral (-D.rootLattice.root i))))
    · rw [(generic D).rootLattice.isRep_generators.e_f_ne _ _ hij,
        D.rootLattice.isRep_generators.e_f_ne _ _ hij, mul_smul, mul_smul]
      exact lower j ih

private theorem vacFun_lower (D : Datum k ι) (x : ι → ℤ) (i : ι)
    (m : VermaModule D.rootLattice (D.weight x)) :
    vacFun D.rootLattice (D.weight x) (D.rootLattice.lowering i • m) = 0 := by
  have hm : m ∈ Submodule.span k (Set.range fun w : List ι =>
      (w.map D.rootLattice.lowering).prod • vermaVac D.rootLattice (D.weight x)) := by
    rw [VermaModule.span_prod_F_smul_vermaVac]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w,rfl⟩ := hm
    simpa only [List.map_cons, List.prod_cons, mul_smul] using
      VermaModule.vacFun_prod_F_smul_vermaVac D.rootLattice (D.weight x) i w
  | zero => rw [smul_zero, map_zero]
  | add _ _ _ _ ih jh => rw [smul_add, map_add, ih, jh, add_zero]
  | smul a _ _ ih => rw [smul_comm, map_smul, ih, smul_zero]

private theorem vacuum (h : Paired D x p m) :
    AtParam D.q (vacFun (generic D).rootLattice ((generic D).weight x) p)
      (vacFun D.rootLattice (D.weight x) m) := by
  induction h with
  | vac => rw [vacFun_vermaVac, vacFun_vermaVac]; exact AtParam.one
  | add _ _ ih jh => rw [map_add, map_add]; exact ih.add jh
  | scale ha _ ih => rw [map_smul, map_smul]; exact ha.mul ih
  | lower => rw [vacFun_lower, vacFun_lower]; exact AtParam.zero

/-- Every translate of a vector paired with zero has zero vacuum coefficient. -/
private theorem translates (h : Paired D x 0 m) (u : D.rootLattice.AlgebraOf)
    (f : VermaModule D.rootLattice (D.weight x) →ₗ[k] k)
    (hf : ∀ y, Paired D x 0 y → f y = 0) : f (u • m) = 0 := by
  induction u using D.rootLattice.induction_on generalizing m f with
  | scalar c => rw [algebraMap_smul, map_smul, hf m h, smul_zero]
  | torus μ =>
    apply hf
    simpa only [smul_zero] using h.toral μ
  | pos i =>
    apply hf
    simpa only [smul_zero] using h.raise i
  | neg i =>
    apply hf
    simpa only [smul_zero] using h.lower i
  | add _ _ ih jh => rw [add_smul, map_add, ih h f hf, jh h f hf, add_zero]
  | mul a b ih jh =>
    rw [mul_smul]
    apply jh h (f.comp (Algebra.lsmul k k (VermaModule D.rootLattice (D.weight x)) a))
    intro y hy
    exact ih hy f hf

private theorem in_maximal (h : Paired D x 0 m) :
    m ∈ VermaModule.maximalSubmodule D.rootLattice (D.weight x) := by
  rw [← Submodule.span_singleton_le_iff_mem, VermaModule.le_maximalSubmodule_iff]
  intro y hy
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [VermaModule.lowerSpan_eq_ker_vacFun, LinearMap.mem_ker]
  refine h.translates u _ fun z hz => ?_
  have e := hz.vacuum
  rw [map_zero] at e
  exact e.zero_right

private theorem word (D : Datum k ι) (x : ι → ℤ) (w : List ι) :
    ∃ p, Paired D x p ((w.map D.rootLattice.lowering).prod •
      vermaVac D.rootLattice (D.weight x)) := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul]; exact ⟨_, vac⟩
  | cons i w ih =>
    obtain ⟨p,h⟩ := ih
    rw [List.map_cons, List.prod_cons, mul_smul]
    exact ⟨_, lower i h⟩

end Paired

/-- Two operators preserving the pairing of Verma vectors induce matching
actions on the simple quotient. -/
private def Matches (D : Datum k ι) (x : ι → ℤ) (r : U (generic D)) (a : U D) : Prop :=
  ∀ ⦃p m⦄, Paired D x p m →
    Paired D x ((generic D).rootLattice.ofRoot r • p) (D.rootLattice.ofRoot a • m)

namespace Matches
variable {r s : U (generic D)} {a b : U D}

private theorem zero : Matches D x 0 0 := by
  intro p m _
  rw [map_zero, map_zero, zero_smul, zero_smul]
  exact Paired.zero

private theorem one : Matches D x 1 1 := by
  intro p m h
  rwa [map_one, map_one, one_smul, one_smul]

private theorem add (h : Matches D x r a) (h' : Matches D x s b) :
    Matches D x (r+s) (a+b) := by
  intro p m hp
  rw [map_add, map_add, add_smul, add_smul]
  exact (h hp).add (h' hp)

private theorem mul (h : Matches D x r a) (h' : Matches D x s b) :
    Matches D x (r*s) (a*b) := by
  intro p m hp
  rw [map_mul, map_mul, mul_smul, mul_smul]
  exact h (h' hp)

private theorem pow (h : Matches D x r a) (n : ℕ) : Matches D x (r^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem scale {u : Frac} {z : k} (h : Matches D x r a) (hu : AtParam D.q u z) :
    Matches D x (u • r) (z • a) := by
  intro p m hp
  rw [map_smul, map_smul, smul_assoc, smul_assoc]
  exact Paired.scale hu (h hp)

private theorem generator (g : Generator ι) :
    Matches D x (gen (generic D) g) (gen D g) := by
  intro p m hp
  cases g with
  | E i => exact hp.raise i
  | F i => exact hp.lower i
  | K i =>
    rw [← K, ← K, LatticeDatum.ofRoot_K, LatticeDatum.ofRoot_K]
    exact hp.toral (D.rootLattice.root i)
  | Kinv i =>
    rw [← Kinv, ← Kinv, LatticeDatum.ofRoot_Kinv, LatticeDatum.ofRoot_Kinv]
    exact hp.toral (-D.rootLattice.root i)

private theorem agrees (h : Matches D x r a) (h' : Matches D x r b) :
    Algebra.lsmul k k (highestSimple D x) a = Algebra.lsmul k k (highestSimple D x) b := by
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (ModuleRep.Action.identify (rootLatticeEquiv D)
    (SimpleModule D.rootLattice (D.weight x))).surjective y
  obtain ⟨m,rfl⟩ := SimpleModule.mk_surjective D.rootLattice (D.weight x) z
  change D.rootLattice.ofRoot a • SimpleModule.mk D.rootLattice (D.weight x) m =
    D.rootLattice.ofRoot b • SimpleModule.mk D.rootLattice (D.weight x) m
  rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, SimpleModule.mk_eq_zero_iff]
  have hm : m ∈ Submodule.span k (Set.range fun w : List ι =>
      (w.map D.rootLattice.lowering).prod • vermaVac D.rootLattice (D.weight x)) := by
    rw [VermaModule.span_prod_F_smul_vermaVac]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w,rfl⟩ := hm
    obtain ⟨p,hp⟩ := Paired.word D x w
    have e := (h hp).sub (h' hp)
    rw [sub_self] at e
    exact e.in_maximal
  | zero => rw [smul_zero, smul_zero, sub_self]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh =>
    rw [smul_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ ih jh
  | smul c _ _ ih =>
    rw [smul_comm, smul_comm (D.rootLattice.ofRoot b), ← smul_sub]
    exact Submodule.smul_of_tower_mem _ _ ih

private theorem exists_of_integral (hf : ∀ i n, quantumFactorial (D.param i) n ≠ 0)
    (x : ι → ℤ) (t : integral D) : ∃ a, Matches D x t.val a := by
  obtain ⟨r,hr⟩ := t
  change ∃ a, Matches D x r a
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have h : ∃ a, Matches D x (root D s i) a := by
        cases s
        · exact ⟨_, generator (.E i)⟩
        · exact ⟨_, generator (.F i)⟩
      obtain ⟨a,ha⟩ := h
      exact ⟨_, (ha.pow n).scale ((AtParam.factorial D i n).inv (hf i n))⟩
    · exact ⟨_, generator (.K i)⟩
    · exact ⟨_, generator (.Kinv i)⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul Frac]
    exact ⟨_, one.scale (AtParam.of_coeff _ c)⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨_, ha.add hb⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨_, ha.mul hb⟩

end Matches

/-- With nonvanishing local factorials, the ordinary highest-weight quotient
carries the specialized divided-power action. No transcendence hypothesis,
finite-type restriction or dominance of the weight is needed for descent. -/
public theorem exists_highestSimple_action
    (hf : ∀ i n, quantumFactorial (D.param i) n ≠ 0) (x : ι → ℤ) :
    ∃ ρ : Specialized D →ₐ[k] Module.End k (highestSimple D x),
      ∀ a : U D, ρ (fromOrdinary D a) = Algebra.lsmul k k (highestSimple D x) a := by
  choose t ht using Matches.exists_of_integral hf x
  let R : U D →ₐ[k] Module.End k (highestSimple D x) := Algebra.lsmul k k (highestSimple D x)
  let g : integral D →+* Module.End k (highestSimple D x) :=
    { toFun := fun r => R (t r)
      map_zero' := ((ht 0).agrees Matches.zero).trans R.map_zero
      map_one' := ((ht 1).agrees Matches.one).trans R.map_one
      map_add' := fun a b =>
        ((ht (a+b)).agrees ((ht a).add (ht b))).trans (map_add R _ _)
      map_mul' := fun a b =>
        ((ht (a*b)).agrees ((ht a).mul (ht b))).trans (map_mul R _ _) }
  have hg (c : Coeff) (a : integral D) : g (c • a) = eval D.q c • g a := by
    have h := ht (c • a)
    rw [Subalgebra.coe_smul, ← IsScalarTower.algebraMap_smul Frac] at h
    exact (h.agrees ((ht a).scale (AtParam.of_coeff D.q c))).trans (map_smul R _ _)
  let := (eval D.q).toAlgebra
  let := Algebra.compHom (Module.End k (highestSimple D x)) (eval D.q)
  let : IsScalarTower Coeff k (Module.End k (highestSimple D x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let f : integral D →ₐ[Coeff] Module.End k (highestSimple D x) := AlgHom.mk' g hg
  let ρ := liftEquiv D _ f
  have eq : ρ.comp (fromOrdinary D) = R := by
    apply QuantumGroup.hom_ext
    intro i
    rw [AlgHom.comp_apply, fromOrdinary_gen, generator]
    have e : ρ (specialize D (symbol D i)) = f (symbol D i) :=
      (AlgHom.liftEquiv_tmul f (1 : k) _).trans (one_smul _ _)
    rw [e]
    apply (ht (symbol D i)).agrees
    rw [symbol_val]
    exact Matches.generator i
  exact ⟨ρ, DFunLike.congr_fun eq⟩

end CatLib.QuantumGroup.Lusztig
