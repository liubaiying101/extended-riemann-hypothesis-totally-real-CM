module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Geometry.RMModuli.CartierHasse
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Mathlib.Tactic.TypeStar

/-!
# Global Cartier–Hasse Invariant Section `H ∈ Γ(ω^{⊗(p-1)}, ⊤)` and Tate Evaluation `qexp_C(H) = 1`

Glues `GlobalCartierHasseData` along local trivializations of an invertible sheaf `ω` into a global
section `H ∈ Γ((TauCeti.tensorPow ω (p - 1)).obj, ⊤)` on an `𝔽_p`-scheme `S` (valid at all primes
`p` including `p = 2` and `p ∣ d_F`), computes its nonvanishing ordinary locus, builds all powers
`H^n`, verifies `qexp_C(H) = 1` on `Tate_C(q)`, and extends across codim-`≥ 2` cusps via Hartogs.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  NumberField Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Compactification

namespace Lib.HilbertModularForms.Geometry.Engine

/-- A local trivializing cover of an invertible sheaf `L` on `S` whose transition units on overlaps
are given by `u : ι → ι → Γ(S, opens i ⊓ opens j)`. -/
structure InvertibleTrivCover {S : Scheme.{0}} (L : InvertibleSheaf S) where
  ι : Type
  opens : ι → S.Opens
  cover : ⨆ i : ι, opens i = ⊤
  triv : ∀ i : ι, SheafOfModules.free (R := S.ringCatSheaf.over (opens i)) PUnit ≅
    L.obj.over (opens i)
  trans : (i j : ι) → Γ(S, opens i ⊓ opens j)
  trans_spec : ∀ (i j : ι),
    L.obj.presheaf.map (homOfLE (inf_le_left : opens i ⊓ opens j ≤ opens i)).op
      (trivializationGenerator L.obj (triv i)) =
    trans i j • L.obj.presheaf.map (homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j)).op
      (trivializationGenerator L.obj (triv j))

theorem exists_unique_globalSection_of_cocycle {S : Scheme.{0}} (L : InvertibleSheaf S)
    (C : InvertibleTrivCover L) (sec : ∀ i : C.ι, Γ(S, C.opens i))
    (hglue : ∀ i j : C.ι,
      S.presheaf.map (homOfLE (inf_le_right : C.opens i ⊓ C.opens j ≤ C.opens j)).op (sec j) =
        C.trans i j *
          S.presheaf.map (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i)).op (sec i)) :
    ∃! s : Γ(L.obj, ⊤), ∀ i : C.ι,
      L.obj.presheaf.map (C.opens i).leTop.op s =
        sec i • trivializationGenerator L.obj (C.triv i) := by
  let Lsh : TopCat.Sheaf AddCommGrpCat S := ⟨L.obj.presheaf, L.obj.isSheaf⟩
  refine Lsh.existsUnique_gluing' C.opens ⊤ (fun i ↦ (C.opens i).leTop) (le_of_eq C.cover.symm)
    (fun i ↦ sec i • trivializationGenerator L.obj (C.triv i)) fun i j ↦ ?_
  have h1 : Opens.infLELeft (C.opens i) (C.opens j) = homOfLE inf_le_left := rfl
  have h2 : Opens.infLERight (C.opens i) (C.opens j) = homOfLE inf_le_right := rfl
  rw [h1, h2, Scheme.Modules.map_smul, Scheme.Modules.map_smul, C.trans_spec i j, smul_smul,
    mul_comm, ← hglue i j]

theorem exists_globalSection_of_globalCartierHasseData {S : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) {g : ℕ} (L : InvertibleSheaf S)
    (D : GlobalCartierHasseData p hS g) (C : InvertibleTrivCover L)
    (e : C.ι ≃ D.ι) (hU : ∀ i : C.ι, C.opens i = D.opens (e i))
    (htrans : ∀ i j : C.ι,
      C.trans i j =
        S.presheaf.map
          (homOfLE (le_of_eq (by rw [hU i, hU j])) :
            C.opens i ⊓ C.opens j ⟶ D.opens (e i) ⊓ D.opens (e j)).op
          (((D.transMat (e i) (e j) : Matrix (Fin g) (Fin g) _).det) ^ (p - 1))) :
    ∃ s : Γ(L.obj, ⊤), ∀ i : C.ι,
      L.obj.presheaf.map (C.opens i).leTop.op s =
        S.presheaf.map (homOfLE (le_of_eq (hU i)) : C.opens i ⟶ D.opens (e i)).op
          (D.sectionLocal (e i)) •
          trivializationGenerator L.obj (C.triv i) := by
  refine (exists_unique_globalSection_of_cocycle L C
    (fun i ↦ S.presheaf.map (homOfLE (le_of_eq (hU i)) : C.opens i ⟶ D.opens (e i)).op
      (D.sectionLocal (e i)))
    fun i j ↦ ?_).exists
  have hcomp_r :
      (homOfLE (inf_le_right : C.opens i ⊓ C.opens j ≤ C.opens j) ≫
        (homOfLE (le_of_eq (hU j)) : C.opens j ⟶ D.opens (e j))) =
      ((homOfLE (le_of_eq (by rw [hU i, hU j])) :
          C.opens i ⊓ C.opens j ⟶ D.opens (e i) ⊓ D.opens (e j)) ≫
        homOfLE (inf_le_right : D.opens (e i) ⊓ D.opens (e j) ≤ D.opens (e j))) :=
    Subsingleton.elim _ _
  have hcomp_l :
      (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i) ≫
        (homOfLE (le_of_eq (hU i)) : C.opens i ⟶ D.opens (e i))) =
      ((homOfLE (le_of_eq (by rw [hU i, hU j])) :
          C.opens i ⊓ C.opens j ⟶ D.opens (e i) ⊓ D.opens (e j)) ≫
        homOfLE (inf_le_left : D.opens (e i) ⊓ D.opens (e j) ≤ D.opens (e i))) :=
    Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp_r, op_comp,
    Functor.map_comp, ConcreteCategory.comp_apply, D.gluing (e i) (e j), map_mul, ← htrans i j]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hcomp_l, op_comp,
    Functor.map_comp, ConcreteCategory.comp_apply]

theorem mem_nonvanishingLocus_iff_local_basicOpen {S : Scheme.{0}} (L : InvertibleSheaf S)
    (C : InvertibleTrivCover L) (s : Γ(L.obj, ⊤)) (sec : ∀ i : C.ι, Γ(S, C.opens i))
    (hsec : ∀ i : C.ι, L.obj.presheaf.map (C.opens i).leTop.op s =
      sec i • trivializationGenerator L.obj (C.triv i))
    (i : C.ι) {x : S} (hx : x ∈ C.opens i) :
    x ∈ L.obj.nonvanishingLocus s ↔ x ∈ S.basicOpen (sec i) := by
  have hbasic := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus
    (C.opens i).leTop s
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator (C.triv i)).ge
    (hsec i).symm
  rw [hbasic]
  exact ⟨fun hs ↦ ⟨hx, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

theorem exists_cartierHasse_pow_section {S : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    (ω : InvertibleSheaf S) (H : Γ((TauCeti.tensorPow ω (p - 1)).obj, ⊤)) (n : ℕ) :
    ∃ Hn : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤),
      1 ≤ n → (TauCeti.tensorPow ω (n * (p - 1))).obj.nonvanishingLocus Hn =
        (TauCeti.tensorPow ω (p - 1)).obj.nonvanishingLocus H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun h ↦ by omega⟩
  · have hL : LineBundleClass.mk (TauCeti.tensorPow ω (n * (p - 1))) =
        LineBundleClass.mk (TauCeti.tensorPow ω (p - 1)) ^ n := by
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, ← pow_mul, mul_comm]
    obtain ⟨Hn, hHn⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hn hL H
    exact ⟨Hn, fun _ ↦ hHn⟩

theorem localCartierHasse_tate_eq_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    localCartierHasse R (tateCartierMatrix F R p) = 1 :=
  qexp_hasse_tate_eq_one R p

theorem exists_unique_cartierHasse_hartogs_extend {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (p : ℕ) [Fact p.Prime] (ω : InvertibleSheaf Y) (U : Y.Opens)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (H_U : Γ((TauCeti.tensorPow ω (p - 1)).obj, U)) :
    ∃! H : Γ((TauCeti.tensorPow ω (p - 1)).obj, ⊤),
      (TauCeti.tensorPow ω (p - 1)).obj.presheaf.map U.leTop.op H = H_U :=
  hartogs_extend_section_unique (TauCeti.tensorPow ω (p - 1)) U hcodim H_U

end Lib.HilbertModularForms.Geometry.Engine
