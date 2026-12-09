module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Mathlib.Tactic.Lemma

/-!
# Local ramified Hecke test-function regularity

Proves `finite_coset_ramBase`, `isLocalTestFn_localRamHeckeTPow`, `localRamHeckeTPow_one`,
`isLocalTestFn_localRamUnitFn`, and `isLocalTestFn_localRamHeckeTFn`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_coset_ramBase {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ}
    {S : Set (GL (Fin 2) (New.LocField (w.below F)))}
    (hS : IsCompact S) (hsupp : ∀ g, φ g ≠ 0 → g ∈ S) :
    {r : GL (Fin 2) (New.LocField (w.below F)) ⧸ localRamBaseSubgroup (w.below F) |
      φ r.out ≠ 0}.Finite := by
  let v := w.below F
  let K_v := New.localIntGL (Fin 2) v
  let K_ram := localRamBaseSubgroup v
  have hKram_le_K : K_ram ≤ K_v :=
    (QBCR.localRamBaseSubgroup_le_localIwahori v).trans (QBCR.localIwahori_le_localIntGL v)
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  let e := QBCR.quotientTowerEquiv K_ram K_v hKram_le_K
  have hfin_q := QBCR.finite_coset_of_isCompact_isOpen K_v (New.isOpen_localIntGL v) hS
  refine ((hfin_q.prod Set.finite_univ).image e).subset fun r hr ↦ ?_
  rcases e.surjective r with ⟨⟨q, u⟩, rfl⟩
  have heq : e (q, u) = QuotientGroup.mk (q.out * u.out.1) := by
    conv_lhs => rw [← Quotient.out_eq' u]
    rfl
  have hk : (q.out * u.out.1)⁻¹ * (e (q, u)).out ∈ K_ram :=
    QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e (q, u))).symm)
  have hmem' : q.out * (u.out.1 * ((q.out * u.out.1)⁻¹ * (e (q, u)).out)) ∈ S := by
    rw [show q.out * (u.out.1 * ((q.out * u.out.1)⁻¹ * (e (q, u)).out)) = (e (q, u)).out by group]
    exact hsupp _ hr
  exact ⟨⟨q, u⟩, ⟨⟨_, K_v.mul_mem u.out.2 (hKram_le_K hk), hmem'⟩, Set.mem_univ _⟩, rfl⟩

lemma isLocalTestFn_localRamHeckeTPow {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    IsLocalTestFn (localRamBaseSubgroup (w.below F)) (localRamHeckeTPow F d w hwσ n) := by
  let v := w.below F; let K_v := New.localIntGL (Fin 2) v; let K_ram := localRamBaseSubgroup v
  have hKram_le_I : K_ram ≤ localIwahori v := QBCR.localRamBaseSubgroup_le_localIwahori v
  have hKram_le_K : K_ram ≤ K_v := hKram_le_I.trans (QBCR.localIwahori_le_localIntGL v)
  obtain ⟨hB1_bi, S₁, hS₁c, hS₁s⟩ := QBCR.localConvPow_spherical_biinv_support v n
  obtain ⟨hBI_bi, S₂, hS₂c, hS₂s⟩ := QBCR.localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram n
  have hη_mul (a b : GL (Fin 2) (New.LocField v)) :
      localQuadChar F d w hwσ (a * b).det =
        localQuadChar F d w hwσ a.det * localQuadChar F d w hwσ b.det := by
    rw [map_mul]; exact QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram a.det b.det
  refine ⟨fun k hk g ↦ ?_, fun k hk g ↦ ?_, ?_⟩
  · have hkr := QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk
    rw [QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n,
      QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n,
      hη_mul, hkr.2.2, one_mul, (hBI_bi k g (hKram_le_I hk)).1, hkr.1, one_mul,
      show localConvPow v K_v (localSphericalHeckeT v) n (k * g) =
          localConvPow v K_v (localSphericalHeckeT v) n g from by
        simpa using hB1_bi g k 1 (hKram_le_K hk) K_v.one_mem]
  · have hkr := QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk
    rw [QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n,
      QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n,
      hη_mul, hkr.2.2, mul_one, (hBI_bi k g (hKram_le_I hk)).2, hkr.1, mul_one,
      show localConvPow v K_v (localSphericalHeckeT v) n (g * k) =
          localConvPow v K_v (localSphericalHeckeT v) n g from by
        simpa using hB1_bi g 1 k K_v.one_mem (hKram_le_K hk)]
  · refine finite_coset_ramBase hd8 w hram (hS₁c.union hS₂c) fun g hg ↦ ?_
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    have h1 : localConvPow v K_v (localSphericalHeckeT v) n g = 0 :=
      Classical.byContradiction fun hne ↦ hnot.1 (hS₁s g hne)
    have h2 : QBCR.localIwahoriTPow F d w hwσ n g = 0 :=
      Classical.byContradiction fun hne ↦ hnot.2 (hS₂s g hne)
    exact hg (by rw [QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n, h1, h2]; ring)

lemma localRamHeckeTPow_one {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    localRamHeckeTPow F d w hwσ 1 = localRamHeckeTFn F d w hwσ := by
  let v := w.below F; let I_v := localIwahori v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_sq (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) : χ u * χ u⁻¹ = 1 := by
    rw [← QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
  have hU_bi := QBCR.localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  ext g
  rw [QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram 1 g,
    localConvPow_one (isLocalTestFn_localSphericalHeckeT v)]
  have hI1 : QBCR.localIwahoriTPow F d w hwσ 1 g =
      QBCR.localIwahoriU1 F d w hwσ g + QBCR.localIwahoriU2 F d w hwσ g := by
    let q₀ : GL (Fin 2) (New.LocField v) ⧸ I_v := QuotientGroup.mk g
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul I_v g
    change localConv v I_v (fun x ↦ QBCR.localIwahoriU1 F d w hwσ x + QBCR.localIwahoriU2 F d w hwσ x)
      (fun x ↦ if x ∈ I_v then χ x else 0) g = _
    rw [localConv, tsum_eq_single q₀ fun q hq ↦ ?_]
    · have hmem : q₀.out⁻¹ * g ∈ I_v := by
        rw [show q₀.out = g * u.1 from hu]; simp [mul_assoc]
      have hinv : (g * u.1)⁻¹ * g = u.1⁻¹ := by group
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, show q₀.out = g * u.1 from hu, hinv,
        (hU_bi u.1 g u.2).2.1, (hU_bi u.1 g u.2).2.2.2]
      calc (QBCR.localIwahoriU1 F d w hwσ g * χ u.1 + QBCR.localIwahoriU2 F d w hwσ g * χ u.1) *
              χ u.1⁻¹ =
            (QBCR.localIwahoriU1 F d w hwσ g + QBCR.localIwahoriU2 F d w hwσ g) *
              (χ u.1 * χ u.1⁻¹) := by ring
        _ = _ := by rw [hχ_sq u.1 u.2, mul_one]
    · have hnot : q.out⁻¹ * g ∉ I_v := fun h ↦ hq (by
        rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  rw [hI1]
  dsimp only [localRamHeckeTFn, localSphericalHeckeT, QBCR.localIwahoriU1, QBCR.localIwahoriU2]
  split_ifs <;> ring

lemma isLocalTestFn_localRamUnitFn {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    IsLocalTestFn (localRamBaseSubgroup (w.below F)) (localRamUnitFn F d w hwσ) :=
  isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram 0

lemma isLocalTestFn_localRamHeckeTFn {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    IsLocalTestFn (localRamBaseSubgroup (w.below F)) (localRamHeckeTFn F d w hwσ) := by
  rw [← localRamHeckeTPow_one hd hd8 hσ w hwσ hram]
  exact isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram 1

end Lib.HilbertGalois
