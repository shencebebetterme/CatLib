/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:30:06 +08:00
-/
import integrations.gln.TensorCorrections

/-! # Simultaneous functional equations for the lower and upper twists -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G FunctionFieldLanglands
open HE HR ProductFormulaTraceTheory ProductFormulaPart05 Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {S T : ValuationSubringSet K} {J : Set (GK K)}
    {c : GK K → PadicAlgClosureIntegers₅ l} {D : ClosureValuationSubring K → ℤ}
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] {d u : ℕ}
    {σ : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R u}

local notation "H₀" => (⊤ : Subgroup (GK K))
local notation "𝓞ₗ" => PadicAlgClosureIntegers₅ l

theorem joint_duality (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (z : WildCharacterFrame p T S J c D)
    (hs : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (T ∪ S) ∪ J) σ)
    (hw : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ J) W) :
    JointEquation p T S (sc (ProductFormulaTraceTheory.up R c) σ) W := by
  have w : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (T ∪ S) ∪ J) W := by
    refine ⟨hw.1,hw.2.1,fun g hg j => hw.2.2 g hg ?_⟩
    rcases j with ⟨t,⟨nt,bt⟩,i⟩|e
    · exact Or.inl ⟨t,⟨nt,fun b => bt (.inr b)⟩,i⟩
    exact Or.inr e
  have ht := open_tensor hs w
  let f : H₀ →* Matrix (Fin d) (Fin d) R × Matrix (Fin u) (Fin u) R :=
    ⟨⟨fun x => (σ x,W x),Prod.ext hs.1.1 w.1.1⟩,
      fun x y => Prod.ext (hs.1.2 _ x.2 _ y.2) (w.1.2 _ x.2 _ y.2)⟩
  have fo : IsOpen (f.ker : Set H₀) := by
    convert (hs.2.1.inter w.2.1).preimage (continuous_subtype_val (p := (· ∈ H₀)))
    ext x
    change (σ x.val,W x.val) = (1,1) ↔ (_ ∧ _) ∧ (_ ∧ _)
    simp
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H₀ := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H₀ isOpen_univ).isCompact
  have : Finite (H₀ ⧸ f.ker) := f.ker.quotient_finite_of_isOpen fo
  obtain ⟨De,b,π,hd,po,pi,unit,vanish,specialize⟩ := wild_model h z f.ker fo
    (fun g hg => Prod.ext (hs.2.2 _ g.2 hg) (w.2.2 _ g.2 hg))
  obtain ⟨ρ,er⟩ := specialize R d σ hs.1 (fun _ e => congrArg Prod.fst e)
  obtain ⟨τ,et⟩ := specialize R (d*u) (tn σ W) ht.1 (fun x e => by
    have a : σ x.val = 1 := congrArg Prod.fst e
    have b : W x.val = 1 := congrArg Prod.snd e
    simp [tn,a,b])
  let M := sc (ProductFormulaTraceTheory.up R c) σ
  have eq : sc (ProductFormulaTraceTheory.up R c) (tn σ W) = tn M W := by
    funext g; simp [M,sc,tn,Matrix.smul_kronecker,Matrix.submatrix_smul]
  rw [eq] at et
  have tens (x : H₀) : τ (π x) = tensorBlock (ρ (π x)) (contra W x) := by
    rw [er,et]
    rfl
  obtain ⟨V,hV,v⟩ := z.fin.2.2.2.2.1
  obtain ⟨F,B,C',hF,pair,dual⟩ := ring_duality h ⊤ (T ∪ S) isOpen_univ (z.fin.1.union z.fin.2.1)
    ⟨V,Or.inr hV,v⟩ De hd π po pi b unit
  have a (o) := (hF o).mp
  have zero (o) (ho : o ∈ F) (hs : below o.out ∈ S) :=
    (pair o ho).vanish (vanish _ (a o ho).1 hs)
  let F' := F.filter fun o => below o.out ∈ T
  refine ⟨F',fun o => ρ (B o),fun o => ρ (C' o),?_,?_,?_⟩
  · intro o
    simp only [F',Finset.mem_filter,hF,Set.mem_union]
    tauto
  · obtain ⟨P,Q,hp,hq,t,e⟩ := dual R d ρ (k1 M) (k1 (contra M))
      (fun x => by rw [er,contra,transpose_factor];rfl) (fun x => by rw [er];rfl)
    refine ⟨P,Q,hp,hq,t,?_⟩
    rw [restrict_product a (fun o ho h => (zero o ho h).1) _ (A := fun o => ρ (B o)) (fun _ _ => rfl),
      restrict_product a (fun o ho h => (zero o ho h).2) _ (A := fun o => ρ (C' o)) (fun _ _ => rfl)] at e
    exact e
  · obtain ⟨P,Q,hp,hq,t,e⟩ := dual R (d*u) τ (k1 (tn M W)) (k1 (contra (tn M W)))
      (fun x => by rw [et,contra,transpose_factor];rfl) (fun x => by rw [et];rfl)
    refine ⟨P,Q,hp,hq,t,?_⟩
    rw [restrict_product a (fun o ho h => (zero o ho h).1) τ.toRingHom
      (A := fun o => tensorBlock (ρ (B o)) (contra W (fr p ⊤ o.out)))
      (fun o ho => tensor_span (a o ho).1 hw (vanish _ (a o ho).1) ρ τ tens
        (pair o ho).first (fun h => ((pair o ho).vanish h).1)),
      restrict_product a (fun o ho h => (zero o ho h).2) τ.toRingHom
      (A := fun o => tensorBlock (ρ (C' o)) (contra W (fr p ⊤ o.out)))
      (fun o ho => tensor_span (a o ho).1 hw (vanish _ (a o ho).1) ρ τ tens
        (pair o ho).second (fun h => ((pair o ho).vanish h).2))] at e
    exact e

open Lean in
run_cmd do
  let axioms ← collectAxioms ``joint_duality
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "joint_duality depends on {ax}"
  logInfo m!"joint_duality uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
