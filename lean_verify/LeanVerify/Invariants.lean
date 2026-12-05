import LeanVerify.Transitions
namespace LeanVerify
def optimus_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= optimus_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
