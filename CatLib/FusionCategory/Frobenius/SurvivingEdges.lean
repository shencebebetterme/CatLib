/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:23:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointObstruction

/-! # Surviving actors must have surviving edges

These tests use the full quotient, including nilpotents. They apply
separately to every positive stage and every orbit at that stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "J" => SimpleClass (Center C)
local notation "N" => fusionMultiplicity ℂ
local notation "F" => restrictionCoeff ℂ (Center.forget C)
variable {R : Type} [CommRing R] [Finite R]
namespace PrimeOrbit
variable {w : SimpleClass C → R}

omit [Finite R] in
theorem Compression.between (c : Compression w) {n : ℕ} {a x : I} {T : Set I}
    (ha : Carries a (piece C (n+1) x) T) (nz : w a ≠ 0) :
    ∃ i ∈ piece C (n+1) x, w i ≠ 0 ∧ ∃ j ∈ T, w j ≠ 0 ∧ (B).Occurs a i j := by
  by_contra! no
  apply nz
  rw [← value_single w a]
  apply c n x T (single a)
  · intro b hb
    by_contra out
    exact hb (by simp [single,show b ≠ a from fun e => out (e.symm ▸ ha)])
  intro i hi vi j hj vj
  have eq : N a.rep i.rep j.rep = 0 := by
    by_contra nz
    exact (Perron.occurs a i j).mpr (Nat.cast_ne_zero.mpr nz) (no i hi vi j hj vj)
  simp [entry,single,Pi.single_apply,ite_mul,product,eq]

omit [Finite R] in
theorem Compression.edge (c : Compression w) {n : ℕ} {a : I}
    (ha : a ∈ (B).upperCentralSeries (n+1)) (nz : w a ≠ 0) (x : I) :
    ∃ i ∈ piece C (n+1) x, w i ≠ 0 ∧ ∃ j ∈ piece C (n+1) x, w j ≠ 0 ∧ (B).Occurs a i j := by
  apply c.between _ nz
  intro i j ij
  have fwd : j ∈ piece C (n+1) i := ⟨a,ha,ij⟩
  exact ⟨fun h => trans (B) (closed_stage (B) _) h fwd,fun h =>
    trans (B) (closed_stage (B) _) h (back (B) (closed_stage (B) _) fwd)⟩

omit [Finite R] in
theorem Compression.diagonal (c : Compression w) (h : FiniteCharacter w)
    {n : ℕ} {x y : I} (only : ∀ i ∈ piece C (n+1) x, w i ≠ 0 → i = y)
    {a : I} (ha : a ∈ (B).upperCentralSeries (n+1)) :
    w a = (N a.rep y.rep y.rep : R) := by
  let e : I := fusionUnitClass ℂ
  have one : product e y y = 1 := by
    have eq := congrArg (fun M : Matrix I I ℤ => M y y) (simpleFusionMatrix_unit (C := C) ℂ)
    simp only [Matrix.one_apply_eq] at eq
    exact eq
  let q := product a y y
  have van : value w (single a - q • single e) = 0 := by
    apply c.square n x
    · intro b hb
      by_cases ba : b = a
      · exact ba.symm ▸ ha
      by_cases be : b = e
      · rw [be,← unit_piece]
        exact (piece_eq_iff _ _ _).mp rfl
      exact (hb (by simp [single,ba,be])).elim
    intro i hi vi j hj vj
    rw [only i hi vi,only j hj vj]
    simp [entry,sub_mul,sum_sub_distrib,single,Pi.single_apply,ite_mul,mul_ite,one,q]
  rw [map_sub,map_smul,value_single,value_single,h.unit,zsmul_eq_mul,mul_one,sub_eq_zero] at van
  simpa [q,product] using van

end PrimeOrbit

section
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    {p : PivotalStructure C} {hs : p.IsSpherical} {V : Set (SimpleClass C)} {l : ℕ}

theorem JointObstruction.edge (h : JointObstruction p hs V l) {n : ℕ} {a : I}
    (ha : a ∈ (B).upperCentralSeries (n+1)) (alive : a ∈ V) (x : I) :
    ∃ i ∈ piece C (n+1) x, i ∈ V ∧ ∃ j ∈ piece C (n+1) x, j ∈ V ∧ (B).Occurs a i j := by
  obtain ⟨A,c,f,w,_,compress,rfl⟩ := h.reduced
  exact compress.edge ha alive x

/-- A surviving label of the preceding stage must connect the two
surviving sets in every pair of refined orbits that it connects at all. -/
theorem JointObstruction.between (h : JointObstruction p hs V l) {n : ℕ} {a x y : I}
    (ha : a ∈ (B).upperCentralSeries n) (alive : a ∈ V) (xy : (B).Occurs a x y) :
    ∃ i ∈ piece C (n+1) x, i ∈ V ∧ ∃ j ∈ piece C (n+1) y, j ∈ V ∧ (B).Occurs a i j := by
  obtain ⟨A,c,f,w,_,compress,rfl⟩ := h.reduced
  apply compress.between _ alive
  intro i j ij
  exact translate (B) (fusionBasedRingData_isFusion ℂ).2 (closed_stage (B) n) ha xy ij

/-- Every surviving simple acts between surviving labels above
each prescribed degree of the universal grading. -/
theorem JointObstruction.graded (h : JointObstruction p hs V l) {a : I}
    (alive : a ∈ V) (g : fusionUniversalGradingGroup ℂ C) :
    ∃ i ∈ V, (fusionUniversalGrading ℂ C).degree i = g ∧
      ∃ j ∈ V, (fusionUniversalGrading ℂ C).degree j =
        (fusionUniversalGrading ℂ C).degree a * g ∧ (B).Occurs a i j := by
  obtain ⟨x,rfl⟩ := fusionUniversalGrading_faithful ℂ C g
  let γ := fusionUniversalGrading ℂ C
  let T := {j | γ.degree j = γ.degree a * γ.degree x}
  have map : PrimeOrbit.Carries a (piece C (0+1) x) T := by
    intro i j ij
    rw [first_piece]
    change γ.degree i = γ.degree x ↔ γ.degree j = _
    rw [γ.mul_degree _ _ _ ij,mul_right_inj]
  obtain ⟨A,c,f,w,_,compress,rfl⟩ := h.reduced
  obtain ⟨i,hi,vi,j,hj,vj,ij⟩ := compress.between map alive
  rw [first_piece] at hi
  exact ⟨i,vi,hi,j,vj,hj,ij⟩

/-- All orbits with a single survivor use one modulus, the characteristic
of the full finite quotient. It cannot divide the grading order. -/
theorem JointObstruction.diagonal (h : JointObstruction p hs V l) :
    ∃ t : ℕ, 2 ≤ t ∧ ¬ t ∣ Nat.card (fusionUniversalGradingGroup ℂ C) ∧
      ∀ (n : ℕ) (x y : I), (∀ i ∈ piece C (n+1) x, i ∈ V → i = y) →
      ∀ a ∈ (B).upperCentralSeries (n+1), (a ∈ V ↔ ¬ t ∣ N a.rep y.rep y.rep) := by
  obtain ⟨A,c,f,w,hw,compress,rfl⟩ := h.reduced
  have one : (1 : A) ≠ 0 := hw.unit.symm.trans_ne h.prime.unit
  let : Nontrivial A := ⟨1,0,one⟩
  refine ⟨ringChar A,?_,?_,fun n x y only a ha => ?_⟩
  · have hpos := CharP.char_ne_zero_of_finite A (ringChar A)
    have ne := CharP.ringChar_ne_one (R := A)
    omega
  · rw [← CharP.cast_eq_zero_iff A (ringChar A)]
    exact left_ne_zero_of_mul (hw.orbits 0 (fusionUnitClass ℂ))
  change w a ≠ 0 ↔ _
  rw [compress.diagonal hw only ha,ne_eq,CharP.cast_eq_zero_iff A (ringChar A)]

end

section
variable (q : PivotalStructure C) (sphere : q.IsSpherical)
include sphere

/-- If deleting x removes every edge of a stage actor on some orbit,
divisibility for the actor implies divisibility for x. The multiplicities
of the removed edges are arbitrary. -/
theorem of_edge_cover (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {a : I} {n : ℕ} (ha : a ∈ (B).upperCentralSeries (n+1))
    (z : I) (cover : ∀ i ∈ piece C (n+1) z, ∀ j ∈ piece C (n+1) z,
      (B).Occurs a i j → i = x ∨ j = x)
    (actor : IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s a))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,Q,_,compress,hx,k⟩ := Residue.common_kernel q sphere s x fail
  have nz : w a ≠ 0 := by
    intro zero
    exact k.miss (i := a) (fun h => h zero) actor
  obtain ⟨i,hi,vi,j,hj,vj,occ⟩ := compress.edge ha nz z
  rcases cover i hi j hj occ with rfl | rfl
  · exact vi hx
  exact vj hx

/-- A whole restriction from a subcategory center cannot consist of
actors whose edges are covered by the target. Each actor can be tested
on its own stage. -/
theorem of_local_edge_covers (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (S : ClosedSimpleClasses ℂ C) (b : SimpleClass (Center S.Category))
    (cover : ∀ a, localRow S b a ≠ 0 → a ≠ x →
      ∃ n z, a ∈ (B).upperCentralSeries (n+1) ∧
        ∀ i ∈ piece C (n+1) z, ∀ j ∈ piece C (n+1) z, (B).Occurs a i j → i = x ∨ j = x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,Q,hw,compress,hx,_⟩ := Residue.common_kernel q sphere s x fail
  obtain ⟨_,t⟩ := PrimeOrbit.common_prime hw
  obtain ⟨a,va,nz,_⟩ := (t.localRows S b 1 (.inl rfl)).2
  change w a ≠ 0 at va
  obtain ⟨n,z,act,only⟩ := cover a nz (fun e => va (e.symm ▸ hx))
  obtain ⟨i,hi,vi,j,hj,vj,occ⟩ := compress.edge act va z
  rcases only i hi j hj occ with rfl | rfl
  · exact vi hx
  exact vj hx

/-- In particular one known actor with zero diagonal at the other
label suffices for a pair, even for a large crossing multiplicity. -/
theorem of_pair_zero_diagonal (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y a : I} (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) (zero : N a.rep y.rep y.rep = 0)
    (actor : IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s a))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_edge_cover q sphere s x ha x _ actor
  intro i hi j hj occ
  rw [pair] at hi hj
  rcases (show i = x ∨ i = y from hi) with e | rfl
  · exact .inl e
  rcases (show j = x ∨ j = i from hj) with e | rfl
  · exact .inr e
  exact ((Perron.occurs ..).mp occ (by rw [Perron.N,zero,Nat.cast_zero])).elim

end

end CatLib.Frobenius.Tower
