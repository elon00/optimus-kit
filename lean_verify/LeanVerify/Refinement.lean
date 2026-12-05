import LeanVerify.Correctness
namespace LeanVerify
def optimus_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (optimus_kitMint optimus_kitInit 2 (2 * optimus_kitUnitCostWei)).isSome = true := by decide
example : optimus_kitMint { optimus_kitInit with locked := 2 } 1 optimus_kitUnitCostWei = none := by decide
example : optimus_kitAcceptOwner optimus_kitInit 0 = none := by decide
end LeanVerify
