module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper1

/-!
# Helper 8 for `FormalMatrices`: Vanishing of Specialization on `J` (`BS2` Lemma 7.6(1))

Proves `specHom_eq_zero_of_mem_J_helper`: any specialization homomorphism `π` agreeing with
`A.nu, A.coeff, A.xVal, A.rhoMat` vanishes on `hIdealJ`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

theorem specHom_eq_zero_of_mem_J_helper {S : RibetInput} (A : AugRelData S)
    (R₀ : Type) [CommRing R₀]
    (nu : Fin A.shape.r → R₀)
    (coeff : Fin (A.shape.k + A.shape.s) → Fin A.shape.r → R₀)
    (x : ((v : Fin A.shape.s) × Fin (A.shape.m v)) → R₀)
    (π : hRPoly A.shape R₀ →+* FractionRing S.𝕋)
    (hπ_nu : ∀ i, π (hFNu A.shape R₀ nu i) = algebraMap S.𝕋 (FractionRing S.𝕋) (A.nu i))
    (hπ_coeff : ∀ u l, π (hFCoeff A.shape R₀ coeff u l) =
      algebraMap S.𝕋 (FractionRing S.𝕋) (A.coeff u l))
    (hπ_x : ∀ p, π (hFX A.shape R₀ x p) = algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal p))
    (hπ_rho : ∀ i, (hFRho A.shape R₀ i).map π = A.rhoMat i)
    {f : hRPoly A.shape R₀} (hf : f ∈ hIdealJ A.shape R₀ nu coeff x) : π f = 0 := by
  change f ∈ RingHom.ker π
  refine (sup_le ?_ (iSup_le fun v ↦ Ideal.span_le.mpr ?_)) hf
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, a, b, rfl⟩
    have hM : (hRelMatForm A.shape R₀ nu coeff u).map π = 0 := by
      have hrel := A.hRel u
      unfold hRelMatForm
      cases hk : A.shape.rowKind u with
      | none =>
        rw [hk] at hrel
        rw [matMap_sum]
        have hsum : ∑ l : Fin A.shape.r,
            (hFCoeff A.shape R₀ coeff u l • hFRho A.shape R₀ l).map π =
            ∑ l : Fin A.shape.r, A.coeff u l • ribetDeltaGen S.ρ S.ψ (A.g l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ext i j
          have hrho := congrFun (congrFun (hπ_rho l) i) j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, π.map_mul,
            hπ_coeff u l] at hrho ⊢
          rw [hrho, Algebra.smul_def]; rfl
        rw [hsum, hrel]
      | some ij =>
        rw [hk] at hrel
        rw [matMap_sub, matMap_mul]
        have h1 : (hFRho A.shape R₀ ij.1 + hFNu A.shape R₀ nu ij.1 • 1).map π =
            ribetDeltaGen S.ρ S.ψ (A.g ij.1) +
              (((S.ψ (A.g ij.1) : S.𝕋ˣ) : S.𝕋) - ((S.χ (A.g ij.1) : S.𝕋ˣ) : S.𝕋)) •
                (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) := by
          ext i j
          have hrho := congrFun (congrFun (hπ_rho ij.1) i) j
          simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, π.map_add, π.map_mul, hπ_nu ij.1, apply_ite, map_one, map_zero] at hrho ⊢
          rw [hrho, Algebra.smul_def]
          by_cases hij : i = j <;> simp [hij, AugRelData.nu, AugRelData.rhoMat]
        have h2 : (hFRho A.shape R₀ ij.2).map π =
            ribetDeltaGen S.ρ S.ψ (A.g ij.2) := hπ_rho ij.2
        have h3 : (∑ l : Fin A.shape.r, hFCoeff A.shape R₀ coeff u l • hFRho A.shape R₀ l).map π =
            ∑ l : Fin A.shape.r, A.coeff u l • ribetDeltaGen S.ρ S.ψ (A.g l) := by
          rw [matMap_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ext i j
          have hrho := congrFun (congrFun (hπ_rho l) i) j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, π.map_mul,
            hπ_coeff u l] at hrho ⊢
          rw [hrho, Algebra.smul_def]; rfl
        rw [h1, h2, h3, hrel, sub_self]
    exact congrFun (congrFun hM a) b
  · rintro _ ⟨σ, τ, _, a, b, rfl⟩
    have hM : (hMForm A.shape R₀ x v σ τ).map π = 0 := by
      let Mv := S.M (A.placeEquiv v).1
      let P := (Mv : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))
      let Pinv := ((Mv⁻¹ : GL (Fin 2) (FractionRing S.𝕋)) :
        Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))
      have hPP : P * Pinv = 1 := by simp [P, Pinv]
      have hPinP : Pinv * P = 1 := by simp [P, Pinv]
      have hconj (ω : Fin (A.shape.m v)) :
          Pinv * (A.rhoMat (A.shape.colL ⟨v, ω⟩) -
              algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal ⟨v, ω⟩) • 1) * P =
            Matrix.of ![![algebraMap S.𝕋 (FractionRing S.𝕋)
                (((S.η (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩ : S.𝕋ˣ) : S.𝕋) -
                  ((S.ξ (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩ : S.𝕋ˣ) : S.𝕋)), 0],
              ![(((Mv⁻¹ * S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) * Mv : GL (Fin 2) (FractionRing S.𝕋)) :
                Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 0), 0]] := by
        have hloc := S.hloc (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩
        have hloc00 :
            ((Mv⁻¹ * S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) * Mv : GL (Fin 2) (FractionRing S.𝕋)) :
              Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 0 =
              algebraMap S.𝕋 (FractionRing S.𝕋)
                ((S.η (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩ : S.𝕋ˣ) : S.𝕋) :=
          hloc.1
        have hloc01 :
            ((Mv⁻¹ * S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) * Mv : GL (Fin 2) (FractionRing S.𝕋)) :
              Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1 = 0 := hloc.2.1
        have hloc11 :
            ((Mv⁻¹ * S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) * Mv : GL (Fin 2) (FractionRing S.𝕋)) :
              Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1 =
              algebraMap S.𝕋 (FractionRing S.𝕋)
                ((S.ξ (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩ : S.𝕋ˣ) : S.𝕋) :=
          hloc.2.2
        have hsub : Pinv * (S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) :
              Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) * P =
            ((Mv⁻¹ * S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) * Mv : GL (Fin 2) (FractionRing S.𝕋)) :
              Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) := by
          simp only [P, Pinv, Units.val_mul]
        have hsc : Pinv * (algebraMap S.𝕋 (FractionRing S.𝕋)
              (((S.ψ (A.g (A.shape.colL ⟨v, ω⟩)) : S.𝕋ˣ) : S.𝕋) + A.xVal ⟨v, ω⟩) •
                (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) * P =
            algebraMap S.𝕋 (FractionRing S.𝕋)
              ((S.ξ (A.placeEquiv v).1 ⟨A.g (A.shape.colL ⟨v, ω⟩), A.hL ⟨v, ω⟩⟩ : S.𝕋ˣ) : S.𝕋) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPinP]
          congr 1; simp [AugRelData.xVal]
        have h1 : A.rhoMat (A.shape.colL ⟨v, ω⟩) -
              algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal ⟨v, ω⟩) • 1 =
            (S.ρ (A.g (A.shape.colL ⟨v, ω⟩)) : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) -
              algebraMap S.𝕋 (FractionRing S.𝕋)
                (((S.ψ (A.g (A.shape.colL ⟨v, ω⟩)) : S.𝕋ˣ) : S.𝕋) + A.xVal ⟨v, ω⟩) • 1 := by
          ext i j
          simp only [AugRelData.rhoMat, ribetDeltaGen, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, map_add]
          rw [Algebra.smul_def]
          ring
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, hsub, hsc]
        ext i j
        revert i j
        rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.smul_apply, Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
          smul_eq_mul, mul_one, mul_zero, sub_zero, map_sub, sub_self,
          hloc00, hloc01, hloc11, and_self]
      have hadj (X : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) :
          (Pinv * X * P).adjugate = Pinv * X.adjugate * P := by
        have h2 (Y : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) :
            Y.adjugate = Y.trace • 1 - Y := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace]
        rw [h2, h2, Matrix.trace_mul_comm (Pinv * X) P, ← Matrix.mul_assoc P,
          hPP, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hPinP]
      let Aσ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) :=
        A.rhoMat (A.shape.colL ⟨v, σ⟩) - algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal ⟨v, σ⟩) • 1
      let Aτ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋) :=
        A.rhoMat (A.shape.colL ⟨v, τ⟩) - algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal ⟨v, τ⟩) • 1
      have hmap_sub (ω : Fin (A.shape.m v)) :
          (hFRho A.shape R₀ (A.shape.colL ⟨v, ω⟩) - hFX A.shape R₀ x ⟨v, ω⟩ • 1).map π =
            A.rhoMat (A.shape.colL ⟨v, ω⟩) -
              algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal ⟨v, ω⟩) • 1 := by
        ext i j
        have hrho := congrFun (congrFun (hπ_rho (A.shape.colL ⟨v, ω⟩)) i) j
        simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, ringHom_map_sub π, ringHom_map_mul π, hπ_x ⟨v, ω⟩,
          apply_ite, map_one, map_zero] at hrho ⊢
        rw [hrho]
        by_cases hij : i = j <;> simp [hij, mul_comm]
      have hmap_adj (X : Matrix (Fin 2) (Fin 2) (hRPoly A.shape R₀)) :
          X.adjugate.map π = (X.map π).adjugate := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.adjugate_fin_two, ringHom_map_neg π]
      have hmapM : (hMForm A.shape R₀ x v σ τ).map π = -Aσ * Aτ.adjugate := by
        rw [hMForm, matMap_mul, matMap_neg, hmap_sub σ, hmap_adj, hmap_sub τ]
      have h0 : Pinv * (-Aσ * Aτ.adjugate) * P = 0 := by
        calc
          Pinv * (-Aσ * Aτ.adjugate) * P
            = -(Pinv * Aσ * P) * (Pinv * Aτ.adjugate * P) := by
                rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
                congr 1
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc P, hPP, Matrix.one_mul]
          _ = -(Pinv * Aσ * P) * (Pinv * Aτ * P).adjugate := by rw [hadj]
          _ = 0 := by
                rw [hconj σ, hconj τ]
                ext i j
                fin_cases i <;> fin_cases j <;>
                  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      have hwrap (X : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) :
          P * (Pinv * X * P) * Pinv = X := by
        rw [Matrix.mul_assoc P ((Pinv * X) * P) Pinv,
          Matrix.mul_assoc (Pinv * X) P Pinv, hPP, Matrix.mul_one,
          ← Matrix.mul_assoc P Pinv X, hPP, Matrix.one_mul]
      calc
        (hMForm A.shape R₀ x v σ τ).map π
          = P * (Pinv * (-Aσ * Aτ.adjugate) * P) * Pinv := by rw [hmapM, hwrap]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    exact congrFun (congrFun hM a) b

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
