import LeanVerify.Invariants
namespace LeanVerify
theorem optimus_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : optimus_kitMint st amt val = none := by
  simp [optimus_kitMint, hLock]

theorem optimus_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * optimus_kitUnitCostWei) : optimus_kitMint st amt val = none := by
  unfold optimus_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem optimus_kit_zero_owner_rejected (st : ContractState) :
    optimus_kitAcceptOwner st 0 = none := by
  simp [optimus_kitAcceptOwner]
end LeanVerify
