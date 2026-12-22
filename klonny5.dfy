include "Klon-KlonLine.dfy"

//moved to Klon-KlonLine.dfy
// lemma KLON_IDENTITY(k : Object, v : Object, m : Klon)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires klonIdentity(k,v,m)
//   requires m.ownersInKlon(k)
//   requires m.objectInKlon(m.o)
//
//   ensures (k == m.o) ==> (k != v)
//   ensures (k == m.o) ==> (v == m.c)
//   ensures (k == m.o) ==> (v.owner == m.clowner)
//   ensures (k == m.o) ==> (v.bound == m.clbound)
//
//   ensures (outside(k, m.o)) ==> (k != m.o)
//   ensures (outside(k, m.o)) ==> (k == v)
//
//   ensures (strictlyInside(k, m.o)) ==> (k != m.o)
//   ensures (strictlyInside(k, m.o)) ==> (k != v)
//   ensures (strictlyInside(k, m.o)) ==> (v.bound == mapThruKlon(k.bound, m))
//   ensures (strictlyInside(k, m.o)) ==> (v.owner == mapThruKlon(k.owner, m))
//
//   {
//     if (k == m.o)
//         {
//         assert (k != v);
//         assert (v == m.c);
//         assert (v.owner == m.clowner);
//         assert (v.bound == m.clbound);
//
//         return;
//         }
//
//     assert k != m.o;
//
//     if (outside(k, m.o))
//         {
//         assert k != m.o;
//         assert k == v;
//
//         return;
//         }
//
//     assert k != m.o;
//     assert not( outside(k, m.o) );
//     STRICTLY_COME_INSIDE(k,m.o);
//     assert strictlyInside(k, m.o);
//
//     assert k != m.o;
//     assert (k != v);
//     assert (v.bound == mapThruKlon(k.bound, m));
//     assert (v.owner == mapThruKlon(k.owner, m));
//   }


lemma STUUUPID(k : Object, v : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires klonIdentity(k,v,m)
  requires m.ownersInKlon(k)
  requires m.objectInKlon(m.o)
  {

//  KLON_IDENTITY(k,v,m);

  if (k == m.o)
    {
                        //            && (k != v)
                        //    && (v == m.c)
                        //    && (v.owner == m.clowner)
                        //    && (v.bound == m.clbound)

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

  }


lemma STXXXPID(k : Object, v : Object, m : Klon)
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires klonIdentity(k,v,m)
  requires m.ownersInKlon(k)
  requires m.objectInKlon(m.o)
  {
  KLON_IDENTITY(k,v,m);

  assert (if (k == m.o) then (
                           && (k != v)
                           && (v == m.c)
                           && (v.owner == m.clowner)
                           && (v.bound == m.clbound)
      )
      else if (outside(k, m.o) ) then (
                          assert k != m.o;
                          k == v
     ) else (
          assert k != m.o;
          STRICTLY_COME_INSIDE(k,m.o);
          assert strictlyInside(k, m.o);
          && (k != v)
          && (v.bound == mapThruKlon(k.bound, m))
          && (v.owner == mapThruKlon(k.owner, m))
        ));


  }
