/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:51:34 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PathClass
public import CatLib.CategoryTheory.Homological.Relative.ShiftEquiv

/-! # Comparison against a fixed projective presentation

For the last link of the string one may always use a fixed relatively
projective presentation. Prefixes may then be compared one degree lower.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
local notation "pc" => precompClass (Adjunction.counit a) k
namespace ExtensionPath
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i

include a k in
theorem pull (S : ExtensionPath U W Z n) (g : Z' ⟶ Z) :
    ∃ T : ExtensionPath U W Z' n, Maps (𝟙 _) T S g := by
  cases S with
  | one A =>
    obtain ⟨B, h⟩ := A.pull a k g
    exact ⟨.one B, .one h⟩
  | snoc S A =>
    obtain ⟨B, h⟩ := A.pull a k g
    exact ⟨S.snoc B, .snoc S.maps_id h⟩

include a k in
/-- Replace the rightmost link by any fixed relatively projective one. -/
theorem compare (S : ExtensionPath U W Z (n+1)) (A : RelativeExtension U X Z)
    (p : IsProjectiveRelativeTo U A.middle) :
    ∃ T : ExtensionPath U W X n, Step (T.snoc A) S := by
  cases S with
  | snoc S B =>
    have := B.seq.split
    obtain ⟨u, hu⟩ := p B.q A.q
    have e : (A.i ≫ u) ≫ B.q = 0 := by rw [assoc, hu, A.seq.zero]
    obtain ⟨T, d⟩ := S.pull a k (B.seq.lift _ e)
    exact ⟨T, .snoc d ⟨u, (B.seq.lift_i _ e).symm, by rw [hu, comp_id]⟩⟩

theorem eta_snoc (S : ExtensionPath U W X n) (T : RelativeExtension U X Z) :
    T.seq.connect a k W (n+1) (S.eta a k) =
      (-1 : ℤ)^(n+1) • (S.snoc T).eta a k := T.seq.connect_yoneda a k W (n+1) _

/-- A fixed projective presentation of each object. -/
def presentation (Z : C) : RelativeExtension U ((R Z).syzygy 1) Z :=
  RelativeExtension.stage (res Z) 0

theorem presentation_projective (Z : C) :
    IsProjectiveRelativeTo U (presentation a Z).middle :=
  (res Z).projective 0

end ExtensionPath

namespace ExtensionPath

theorem eta_surjective : Function.Surjective (eta a k (Z := Z) (W := W) (n := n)) := by
  induction n generalizing Z with
  | zero =>
    intro x
    obtain ⟨S, h⟩ := RelativeExtension.eta_surjective a k x
    exact ⟨.one S, h⟩
  | succ n ih =>
    intro x
    let A := presentation a Z
    obtain ⟨y, hy⟩ := A.seq.connect_surjective a k W (n+1) (presentation_projective a Z)
      ((-1 : ℤ)^(n+1) • x)
    obtain ⟨S, rfl⟩ := ih y
    refine ⟨S.snoc A, ?_⟩
    rw [eta_snoc] at hy
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using
      congrArg (fun z => (-1 : ℤ)^(n+1) • z) hy

def toQuot (S : ExtensionPath U W Z n) : YonedaExtSucc U Z W n := Quot.mk Step S

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
/-- A common terminal link may be appended throughout a zigzag. -/
theorem snoc_congr {S T : ExtensionPath U W X n} (A : RelativeExtension U X Z)
    (h : S.toQuot = T.toQuot) : (S.snoc A).toQuot = (T.snoc A).toQuot := by
  let f : YonedaExtSucc U X W n → YonedaExtSucc U Z W (n+1) :=
    Quot.map (fun B => B.snoc A) (fun _ _ u => Maps.snoc u A.maps_id)
  exact congrArg f h

/-- Equal classes are connected by a zigzag whose endpoint maps are identities. -/
theorem congr_of_eta_eq {S T : ExtensionPath U W Z n}
    (h : S.eta a k = T.eta a k) : S.toQuot = T.toQuot := by
  induction n generalizing Z with
  | zero =>
    cases S with
    | one A =>
      cases T with
      | one B => exact Quot.sound (Maps.one ((A.maps_id_iff a k B).mpr h))
  | succ n ih =>
    let A := presentation a Z
    have p := presentation_projective a Z
    obtain ⟨S', s⟩ := S.compare a k A p
    obtain ⟨T', t⟩ := T.compare a k A p
    refine (Quot.sound s).symm.trans ((snoc_congr A (ih ?_)).trans (Quot.sound t))
    apply (A.seq.connect_bijective a k W (n+1) p (Nat.succ_pos n)).injective
    rw [eta_snoc, eta_snoc, eta_eq a k s, eta_eq a k t, h]

end ExtensionPath

end CatLib
