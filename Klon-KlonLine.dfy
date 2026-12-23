////
////  KlonLine aka "clone line"
////

include "Klon.dfy"
include "Bound.dfy"


////////////////////////////////////////////
//core definitions of klonLine

predicate klonReady(m : Klon) : (b : bool) ///like Ready, should be built in to the type
  //constant true facts about all Klons!
  reads {}
  ensures (m.m.Values <= m.hns())
  ensures b ==> (forall x <- m.hns() :: x.Ready())
  ensures b ==> AllReady(m.m.Values)
  {
    && (m.o in m.oHeap)    //need so we don't need a reads clause about m.o
    && (m.o.Ready())  // do we want Valid too?
    && (m.objectInKlon(m.o))
    && (m.m[m.o] == m.c)
    && (m.o.AMFX == m.o_amfx)
    && (m.o.AMFO == m.o_amfx+{m.o})
    && (m.clowner == m.c.owner)
    && (m.clbound == m.c.bound)
    && ((m.c.AMFX  == m.c_amfx))
    && ((m.c.AMFB  == m.c_amfb))
    && boundsOK(m.o.owner, m.o.bound) ///note - direct implementation is lurking below!?!
    // && (flatten(m.clbound) >= m.o.AMFB)  //WHAT THE FUCK?              ///      |
    && (m.oHeap >= m.c_amfx >= flatten(m.clbound) >= flatten(m.o.bound))  /// <----+

//following added in from the old apoCalidse()...
    && (m.m.Keys <= m.oHeap)
    && (m.m.Values <= m.hns())
    // && (m.objectInKlon(o))   //this was originally two predicates
    && (forall x <- m.hns() :: x.Ready()) //whatt bno value owners ready??
    && (forall x <- m.m.Keys :: m.objectInKlon(x) && m.m[x].Ready())
    && (m.c_amfx <= m.oHeap)
  }

predicate {:timeLimit 30} klonCalid(m : Klon)
//  requires klonReady(m)  //?
  reads m.hns()
{
  && klonReady(m)
  && klonPivot(m)
  && klonAllLines(m)
  && klonHeap(m)
}

predicate klonHeap(m : Klon)
  requires klonReady(m)
  reads m.hns()
{
  && (forall x <- m.oHeap    :: x.Context(m.oHeap))
  && (forall x <- m.m.Values :: x.Context(m.hns()))
}

lemma KLON_HEAP_VALID(m : Klon)
  requires klonReady(m)
  requires klonHeap(m)
   ensures forall x <- m.oHeap    :: x.Ready()
   ensures forall x <- m.m.Keys   :: x.Ready()
   ensures forall x <- m.m.Keys   :: m.m[x].Ready()
   ensures forall x <- m.m.Values :: x.Ready()
   ensures forall x <- m.oHeap    :: x.Valid()
   ensures forall x <- m.m.Keys   :: x.Valid()
   ensures forall x <- m.m.Keys   :: m.m[x].Valid()
   ensures forall x <- m.m.Values :: x.Valid()
{
  reveal Object.Context();
  assert m.m.Keys <= m.oHeap;
  assert forall x <- m.m.Keys   :: m.m[x] in m.m.Values;
  assert forall x <- m.oHeap    :: x.Context(m.oHeap);
  assert forall x <- m.m.Values :: x.Context(m.hns());
}

lemma WidenTheHeap(m : Klon)
  requires klonReady(m)
  requires forall x <- m.oHeap :: x.Context(m.oHeap)
   ensures forall x <- m.oHeap :: x.Context(m.hns())
{}

predicate klonAllLines(m : Klon) : (r : bool)
  requires klonReady(m)
  reads m.hns()
  {forall k <- m.m.Keys :: klonLine(k, m.m[k], m)}

predicate klonLine(k : Object, v : Object, m : Klon)
  //Ward Cunningham - the simplest thing that could possibly work...
  //now chopped up into bits
  //this should answer this qustion **is k,v OK in this klon**
  //should work whether or not it's in there or not
  requires klonReady(m)
  reads m.hns(), k, v
{
      && klonBound(k,v,m)
      && klonModes(k,v,m)
      && klonGeometry(k,v,m)
      && klonIdentity(k,v,m)
}


predicate klonPivot(m : Klon)
  requires klonReady(m)
 reads m.hns()
{
  && m.o.Valid() && m.o.Context(m.oHeap)
  && m.c.Valid() && m.c.Context(m.hns({m.c}))
}


predicate OLD_klonPivot(m : Klon)
  requires klonReady(m)
  reads m.hns()
{
  && (m.o.Ready() && m.o.Valid() && m.o.Context(m.oHeap) && m.objectInKlon(m.o))
  && (m.m[m.o] == m.c) && m.c.Valid() && m.c.Context(m.hns({m.c}))
  && boundsOK(m.o.owner, m.o.bound)     // isn't tbis in READY
  && (m.o.AMFX == m.o_amfx)
  && (m.o.AMFO == m.o_amfx+{m.o})
  && (m.clowner == m.c.owner)
  && (m.clbound == m.c.bound)
  &&((m.c.AMFX  == m.c_amfx))
  &&((m.c.AMFB  == m.c_amfb))
  && boundsOK(m.o.owner, m.o.bound) ///note - direct implementation is lurking below!?!
  // && (flatten(m.clbound) >= m.o.AMFB)  //WHAT THE FUCK?              ///      |
  && (m.oHeap >= m.c_amfx >= flatten(m.clbound) >= flatten(m.o.bound))  /// <----+
}





predicate klonBound(k : Object, v : Object, m : Klon)
  requires klonReady(m)
  reads m.hns(), k, v
{
  && (k.Ready() && (k in m.oHeap)    && k.Valid() && k.Context(m.oHeap))
  && (v.Ready() && (v in m.hns({v})) && v.Valid() && v.Context(m.hns({v})))

  && (m.m.Keys >= k.AMFX)
  && (k.AMFO   >  k.AMFB) //nuclear war is good
  && (v.AMFO   >  v.AMFB) //nuclear war is good
  && (v.AMFB   >= k.AMFB)
}

lemma KLON_SKIPPY_BOUND(k : Object, v : Object, m : Klon)
  requires klonReady(m)
  requires && (k.Ready() && (k in m.oHeap)    && k.Valid() && k.Context(m.oHeap))
  requires && (v.Ready() && (v in m.hns({v})) && v.Valid() && v.Context(m.hns({v})))
  requires klonBound(k,v,m)

  requires (k.AMFO >  k.AMFB)
  requires (v.AMFO >= v.AMFB)  // (v.AMFO >= v.AMFB);
  requires (v.AMFB >= k.AMFB)

   ensures (v.AMFO >  k.AMFB)
{
    assert (k.AMFO >  k.AMFB);
    assert (v.AMFO >  v.AMFB);  // (v.AMFO >= v.AMFB);
    assert (v.AMFB >= k.AMFB);

    assert (v.AMFO >  k.AMFB);
 }

predicate klonModes(k : Object, v : Object, m : Klon)
  requires klonReady(m)
  reads m.hns(), k, v
  //field modes
  reads k, v
{
  k.fieldModes == v.fieldModes
  // true
}


predicate klonGeometry(k : Object, v : Object, m : Klon)
  //the geometric constraints -- all compatible iwth "old" version
  requires klonReady(m)
  // reads m.hns(), k, v   //cos ownership is constant RIGHT
{
  && (m.o.Ready())           //precond?
  && (m.objectInKlon(m.o))  //precond?

  && ( (k == m.o)       <==>  (v == m.c)  )
  && ((inside(k, m.o))   ==> (k.AMFB  <= m.o.AMFB)) //hmmmm //GREENLAND
  && (outside(k, m.o)   <==>  (v == k))
  && ( inside(k, m.o)   <==>  inside(v, m.c) )
  && (outside(k, m.c))
  && ((inside(k,m.o)) ==> (v !in m.oHeap))
}

lemma EXTRA_GEMO(k : Object, v : Object, m : Klon)
  requires klonReady(m)
  requires klonGeometry(k,v,m)
   ensures ( outside(k, m.o)   <==>  outside(v, m.c) )
{}

predicate klonIdentity(k : Object, v : Object, m : Klon) : (r : bool)
  requires klonReady(m)
//  reads m.hns(), k, v
  {
  && (m.ownersInKlon(k))
  && (m.objectInKlon(m.o))

  && (if (k == m.o) then (
                           && (k != v)
                           && (v == m.c)
                           && (v.owner == m.clowner)
                           && (v.bound == m.clbound)
      )
      else if (outside(k, m.o) ) then (
                          assert k != m.o;
                          k == v
     ) else (
          assert strictlyInside(k, m.o);
          assert k != m.o;
          && (k != v)
          && (v.bound == mapThruKlon(k.bound, m))
          && (v.owner == mapThruKlon(k.owner, m))
        ))
}


lemma KlonIdentityFrom(k : Object, v : Object, m : Klon, m' : Klon)
    requires klonReady(m')
    requires k.Ready()
    requires v.Ready()

    requires m'.ownersInKlon(k)
    requires m'.objectInKlon(m.o)
    requires klonIdentity(k,v,m')

    requires klonReady(m)
    requires m.from(m')

     ensures m.ownersInKlon(k)
     ensures m.objectInKlon(m.o)
     ensures klonIdentity(k,v,m)
   {
    assert m.m.Keys >= m'.m.Keys;

    assert klonIdentity(k,v,m');

    if (k == m.o) { assert klonIdentity(k,v,m); }
      else if (outside(k, m.o) ) { assert klonIdentity(k,v,m); }
      else
      {
          assert mapThruKlon(k.bound, m) == mapThruKlon(k.bound, m');
          assert mapThruKlon(k.owner, m) == mapThruKlon(k.owner, m');
          assert klonIdentity(k,v,m);
      }

    assert klonIdentity(k,v,m);

   }



lemma {:timeLimit 20} EXTRA_KLON_LINE(k : Object, v : Object, m : Klon)
  requires klonReady(m)
  requires klonCalid(m)
  requires klonLine(k,v,m)
   ensures forall o <- k.owner :: klonLine(o, m.m[o], m)
   ensures forall o <- k.AMFX  :: klonLine(o, m.m[o], m)
{
  assert m.ownersInKlon(k);
  forall o <- k.owner ensures (klonLine(o, m.m[o], m)) //by
  {
    assert o in m.m.Keys;
    assert klonLine(o, m.m[o], m);
  }

  assert m.ownersInKlon(k);
  forall o <- k.AMFX ensures (klonLine(o, m.m[o], m)) //by
  {
    assert o in m.m.Keys;
    assert klonLine(o, m.m[o], m);
  }

}


// // // // // //  // // // // // //  // // // // // //  // // // // // //  // // // // // //  // // // // // //  // // // // // /


lemma KlonReadyFromKV(m : Klon, m' : Klon, k : Object, v : Object)
  requires m.from(m')
  requires klonReady(m')

  requires k !in m'.m.Keys
  requires v !in m'.m.Values
  requires klonVMapOK(m'.m)
  requires klonCanKV(m', k, v)
  requires m == m'.(m:=vmapKV(m'.m,k,v))

   ensures (m.m.Keys - m'.m.Keys) == {k}
   ensures k in m'.oHeap
   ensures m.objectInKlon(k)

   ensures m.m.Values == m'.m.Values + {v}
   ensures m.hns() >= m'.hns() + {k, v}
//   ensures (m.hns() - m'.hns()) == {k, v}

   ensures klonReady(m)
   {
    KlonReadyFrom(m,m');
   }

lemma KlonReadyFrom(m : Klon, m' : Klon)
  requires klonReady(m')
  requires m.from(m')

  requires (m.m.Keys - m'.m.Keys) <= m'.oHeap
  requires forall x : Object <- (m.hns() - m'.hns())   :: x.Ready()
  requires forall x : Object <- (m.m.Keys - m'.m.Keys) :: m.objectInKlon(x)

   ensures klonReady(m)
  {
    assert
    && (m.o in m.oHeap)
    && (m.o.Ready())
    && (m.objectInKlon(m.o))
    && (m.m[m.o] == m.c)
    && (m.o.AMFX == m.o_amfx)
    && (m.o.AMFO == m.o_amfx+{m.o})
    && (m.clowner == m.c.owner)
    && (m.clbound == m.c.bound)
    && ((m.c.AMFX  == m.c_amfx))
    && ((m.c.AMFB  == m.c_amfb))
    && boundsOK(m.o.owner, m.o.bound) ///note - direct implementation is lurking below!?!
    // && (flatten(m.clbound) >= m.o.AMFB)  //WHAT THE FUCK?              ///      |
    && (m.oHeap >= m.c_amfx >= flatten(m.clbound) >= flatten(m.o.bound))  /// <----+
    && (m.c_amfx <= m.oHeap)
    ;

    assert m.oHeap == m'.oHeap; //from from
    assert (m.m.Keys - m'.m.Keys) <= m'.oHeap;
    assert forall x : Object <- (m.hns() - m'.hns())   :: x.Ready();
    assert forall x : Object <- (m.m.Keys - m'.m.Keys) :: m.objectInKlon(x);

    assert
    && (m.m.Keys <= m.oHeap)
    && (m.m.Values <= m.hns())
    && (forall x <- m.hns() :: x.Ready())
    && (forall x <- m.m.Keys :: m.objectInKlon(x))
     ;
  }


lemma KlonLineFrom(k : Object, v : Object, m : Klon, m' : Klon)
  //given klonLine(k,v,m') move to klonLine(k,v,m)
  requires klonReady(m')
  requires klonLine(k,v,m')

  requires klonReady(m)  //requires or ensures???
  requires m.from(m')
   ensures klonLine(k,v,m)
{
  assert klonBound(k,v,m')  ==> klonBound(k,v,m);
  assert klonModes(k,v,m')  ==> klonModes(k,v,m);
  assert klonGeometry(k,v,m')  ==> klonGeometry(k,v,m);

  KlonIdentityFrom(k,v,m,m');
  assert klonIdentity(k,v,m')  ==> klonIdentity(k,v,m);
}



//
// lemma KLF_Line(m : Klon, m' : Klon)
//     requires klonReady(m')
//     requires klonCalid(m')
//      ensures klonAllLines(m')
//    requires m.from(m')
//
//
//   requires (m.m.Keys - m'.m.Keys) <= m'.oHeap
//   requires forall x : Object <- (m.hns() - m'.hns())       :: x.Ready()
//   requires forall x : Object <- (m.m.Keys   - m'.m.Keys)   :: m.objectInKlon(x)
//   requires forall x : Object <- (m.m.Keys   - m'.m.Keys)   :: klonLine(x,m.m[x],m')
//   requires forall x : Object <- (m.m.Values - m'.m.Values) :: x.Context(m.hns())
//
//      ensures klonReady(m)
//      ensures klonCalid(m)
//      ensures klonAllLines(m)
// {
//
//   forall x <- m.m.Keys ensures m.objectInKlon(x) //by
//   {
//     if (x in m'.m.Keys) {
//         assert m'.objectInKlon(x);
//         assert m'.bjectInKlon(x);
//         assert klonLine(x,m'.m[x],m');
//
//     } else {
//        assert x !in m'.m.Keys;
//        assert x  in  m.m.Keys;
//        assert x  in (m.m.Keys - m'.m.Keys);
//        assert m.objectInKlon(x);
//     }
//   }
// }


lemma KlonCalidFrom(m : Klon, m' : Klon)
  requires klonReady(m')
  requires klonCalid(m')

  requires m.from(m')

  requires (m.m.Keys - m'.m.Keys) <= m'.oHeap
  requires forall x : Object <- (m.hns() - m'.hns())       :: x.Ready()
  requires forall x : Object <- (m.m.Keys   - m'.m.Keys)   :: m.objectInKlon(x)
  requires forall x : Object <- (m.m.Keys   - m'.m.Keys)   :: klonLine(x,m.m[x],m')
  requires forall x : Object <- (m.m.Values - m'.m.Values) :: x.Context(m.hns())

   ensures klonReady(m)
   ensures klonCalid(m)
  {
    KlonReadyFrom(m, m');
    assert m.oHeap == m'.oHeap;

    assert
      && klonReady(m')
      && klonPivot(m')
      && klonAllLines(m')
      && klonHeap(m')
      ;

    assert (forall x : Object <- m'.m.Values :: x.Context(m.hns()));
    assert (forall x : Object <- (m.m.Values - m'.m.Values) :: x.Context(m.hns()));
    assert (m.m.Values - m'.m.Values + m'.m.Values) == m.m.Values;
    assert (forall x : Object  <- m.m.Values :: x.Context(m.hns()));


    assert
      && (forall x <- m.oHeap    :: x.Context(m.oHeap))
      && (forall x <- m.m.Values :: x.Context(m.hns()))
      ;

    assert (forall x : Object <- m'.m.Keys :: klonLine(x,m'.m[x],m'));
    assert (forall x : Object <- m'.m.Keys :: m.m[x] == m'.m[x]);
    assert (forall x : Object <- m'.m.Keys :: klonLine(x,m.m[x],m'));
    forall x : Object <- m'.m.Keys ensures (klonLine(x,m.m[x],m))  //by
      {
         assert klonLine(x,m.m[x],m');
            KlonLineFrom(x,m.m[x],m,m');
         assert klonLine(x,m.m[x],m);
      }

    assert (forall x : Object <- (m.m.Keys - m'.m.Keys) :: klonLine(x,m.m[x],m'));
    forall x : Object <- (m.m.Keys - m'.m.Keys) ensures (klonLine(x,m.m[x],m))  //by
      {
         assert klonLine(x,m.m[x],m');
            KlonLineFrom(x,m.m[x],m,m');
         assert klonLine(x,m.m[x],m);
      }

    assert (m.m.Keys - m'.m.Keys + m'.m.Keys) == m.m.Keys;
    assert (forall x : Object  <- m.m.Keys :: klonLine(x,m.m[x],m));

    assert
      && klonReady(m)
      && klonPivot(m)
      && klonAllLines(m)
      && klonHeap(m)
      ;
  }
















//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//
//=//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//=//
//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//====//

//


lemma ComeTheFuckOn(o : Object)
 requires o.Ready()
  ensures allAMFOs(o.owner) < allAMFOs({o})
 {
  assert allAMFOs({o}) == allAMFOs(o.owner) + {o};
 }

 lemma ComeTheFuckOwner(oo : Owner)
 requires AllReady(oo)
  ensures forall o <- oo :: allAMFOs(oo) >= allAMFOs({o})
  ensures 2 > 1
  ensures 2 decreases to 1
  ensures forall o <- oo :: allAMFOs(oo) nonincreases to allAMFOs({o})
  ensures forall o <- oo :: (allAMFOs(oo), 2 decreases to allAMFOs({o}), 1)
 {}

function {:timeLimit 10} internalOwners(o : Object, m : Klon) : Owner
  decreases allAMFOs({o}), 1
//      reads m.hns()
   requires klonReady(m)
   //requires klonCalid(m)
   requires o.Ready()
   requires o in m.m.Keys
   {
    if (strictlyInside(o,m.o))
      then ComeTheFuckOn(o); ({o} +  internalFlatten(o.owner, m))
      else {}
   }

function {:timeLimit 20} internalFlatten(oo : Owner, m : Klon) : Owner
  decreases allAMFOs(oo), 2
//      reads m.hns()
   requires klonReady(m)
  // requires klonCalid(m)
   requires forall o <- oo :: o.Ready()
   requires oo <= m.m.Keys
    {
     assert forall o <- oo :: o.Ready();
     assert forall o <- oo :: ( allAMFOs(oo) >= o.AMFO );

   //  assert forall o <- oo :: ( allAMFOs(oo) decreases to o.AMFO );
     forall o : Object <- oo ensures ( allAMFOs(oo), 2  decreases to allAMFOs({o}), 1 ) //by
       {
          ComeTheFuckOwner(oo);
       }

//  assert  allAMFOs(oo) decreases to allAMFOs(o.owner);
//  assert  allAMFOs({}) ,lts

     ( set o : Object <- oo, ooo <- internalOwners(o,m) :: ooo )
    }

//


lemma KLON_IDENTITY(k : Object, v : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires klonIdentity(k,v,m)
  requires m.ownersInKlon(k)
  requires m.objectInKlon(m.o)

  ensures (k == m.o) ==> (k != v)
  ensures (k == m.o) ==> (v == m.c)
  ensures (k == m.o) ==> (v.owner == m.clowner)
  ensures (k == m.o) ==> (v.bound == m.clbound)

  ensures (outside(k, m.o)) ==> (k != m.o)
  ensures (outside(k, m.o)) ==> (k == v)

  ensures (strictlyInside(k, m.o)) ==> (k != m.o)
  ensures (strictlyInside(k, m.o)) ==> (k != v)
  ensures (strictlyInside(k, m.o)) ==> (v.bound == mapThruKlon(k.bound, m))
  ensures (strictlyInside(k, m.o)) ==> (v.owner == mapThruKlon(k.owner, m))

  {
    if (k == m.o)
        {
        assert (k != v);
        assert (v == m.c);
        assert (v.owner == m.clowner);
        assert (v.bound == m.clbound);

        return;
        }

    assert k != m.o;

    if (outside(k, m.o))
        {
        assert k != m.o;
        assert k == v;

        return;
        }

    assert k != m.o;
    assert not( outside(k, m.o) );
    STRICTLY_COME_INSIDE(k,m.o);
    assert strictlyInside(k, m.o);

    assert k != m.o;
    assert (k != v);
    assert (v.bound == mapThruKlon(k.bound, m));
    assert (v.owner == mapThruKlon(k.owner, m));
  }
